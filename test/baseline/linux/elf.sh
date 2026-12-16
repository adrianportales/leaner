#!/bin/sh
# Run in a fresh offline baseline container as described in the binary study.
set -eu
export LC_ALL=C
unset LEANER_TYPESCRIPT
root=$PWD
npm ci --offline --ignore-scripts --no-audit --no-fund >&2
node --input-type=module <<'JS'
import { checkFiles } from './test/baseline/check.mjs';
import sources from './test/proofs/sources.json' with { type: 'json' };
import profile from './specs/coverage/profile.json' with { type: 'json' };
checkFiles('.', {
  'examples/Quota.ts': '0235721fdaee774926093558f7995a4d6ae543f20f77232bf5360eaf47dda729',
  'examples/Quota.lean': sources['examples/Quota.lean'],
  'src/typescript.cjs': profile.versions.adapterSha256,
});
checkFiles('node_modules/typescript/lib', profile.versions.typescript.sha256);
JS

mkdir trial
cd trial
for source in src-a src-b; do
  mkdir "$source"
  cp -R "$root"/src "$root"/Leaner "$root"/Cargo.lock "$root"/Cargo.toml "$source"
done
for run in aa aa2 ab ba; do
  case "$run" in
    aa|aa2) src=src-a; obj=obj-a ;;
    ab) src=src-a; obj=obj-b ;;
    ba) src=src-b; obj=obj-a ;;
  esac
  echo "Building $run with $src and $obj" >&2
  export CARGO_TARGET_DIR=$PWD/$obj
  dest=$PWD/install
  mkdir "$obj" "$dest" "$run"
  (
    cd "$src"
    cargo build --quiet --locked --offline
    cargo install --quiet --locked --offline --path . --root "$dest"
  )
  cp "$obj/debug/leaner" "$run/debug"
  cp "$dest/bin/leaner" "$run/release"
  # Keep the binaries and move both outputs aside before reusing the paths.
  mv "$obj" "$dest" "$run/"
  for name in "$run/debug" "$run/release"; do
    sha256sum "$name"
    wc -c "$name"
    readelf -n "$name" | grep 'Build ID'
    set -- --namespace Quota --check "$root/examples/Quota.ts" -o "$root/examples/Quota.lean"
    LEANER_TYPESCRIPT="$root/node_modules/typescript" "$name" --verify "$@"
    code=0
    "$name" --json "$@" 2>error || code=$?
    test "$code" = 2
    grep -qF '"code":"CLI_TYPESCRIPT"' error
    grep -qF "$PWD/$src/node_modules/typescript" error
  done
done

for profile in debug release; do
  cmp "aa/$profile" "aa2/$profile"
  cmp "aa/$profile" "ab/$profile"
  echo "$profile source move, zero-based offsets"
  readelf -SW "aa/$profile" > sections
  readelf -SW "ba/$profile" > moved
  cmp sections moved
  code=0
  cmp -l "aa/$profile" "ba/$profile" > changes || code=$?
  test "$code" = 1
  # cmp uses one-based decimal positions. readelf gives hexadecimal file offsets.
  awk '
    NR == FNR {
      if (sub(/^ *\[ *[0-9]+\] +/, "") && $2 != "NOBITS" && $1 ~ /^\./) {
        start[$1] = ("0x" $4) + 0
        end[$1] = start[$1] + ("0x" $5)
      }
      next
    }
    {
      offset = $1 - 1
      for (s in start) {
        if (offset >= start[s] && offset < end[s]) {
          if (!count[s]++) printf "%s first difference 0x%x\n", s, offset
          if (s == ".rodata" && ($2 != "141" || $3 != "142")) exit 1
          next
        }
      }
      exit 1
    }
    END {
      for (s in count) {
        print s, count[s]
        if (s != ".rodata" && s != ".note.gnu.build-id" && s !~ /^\.debug_(info|str)$/) exit 1
      }
      if (count[".rodata"] != 1) exit 1
    }
  ' sections changes
  grep -aobF "$PWD/src-a" "aa/$profile"
done

# Diagnose DWARF separately. Never modify either executable or its raw digest.
for run in aa ba; do
  path="$PWD/src-${run%?}"
  readelf --debug-dump=info "$run/debug" > info
  grep -m1 'DW_AT_comp_dir' info
  sed -E -e 's/\(indirect string, offset: [^)]+\)/(indirect string)/g' \
    -e "s,$path,<source>,g" info > "$run/info"
  objcopy --dump-section ".debug_str=$run/str" "$run/debug" "$run/copy"
  sed -z -e "s,$path,<source>,g" "$run/str" > strings
  sort -z strings > "$run/sorted"
done
cmp aa/sorted ba/sorted
cmp aa/info ba/info
sha256sum aa/sorted aa/info
