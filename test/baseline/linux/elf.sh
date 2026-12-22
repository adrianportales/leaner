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
  cp -R "$root"/src "$root"/Leaner "$root"/Cargo.lock "$root"/Cargo.toml "$root"/lean-toolchain "$source"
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

# The release linker can number LLVM symbols differently on relocation.
# Check their names, addresses, sizes, bindings and visibility before
# comparing copies without the static symbol and string tables. Keep the
# original files intact for all identity and publication checks.
for run in aa ba; do
  readelf -Ws "$run/release" > "$run/symbols"
  readelf -p .strtab "$run/release" > "$run/names"
  sed -E -e 's/^ *[0-9]+: +//' -e 's/\.llvm\.[0-9]+$/.llvm.N/' "$run/symbols" > "$run/records"
  sort "$run/records" > "$run/symbols.sorted"
  sed -E -e 's/^ *\[ *[0-9a-f]+\] +//' -e 's/\.llvm\.[0-9]+$/.llvm.N/' "$run/names" > "$run/records"
  sort "$run/records" > "$run/names.sorted"
  objcopy --strip-all "$run/release" "$run/release-image"
done
cmp aa/symbols.sorted ba/symbols.sorted
cmp aa/names.sorted ba/names.sorted
sha256sum aa/symbols.sorted aa/names.sorted

for profile in debug release; do
  cmp "aa/$profile" "aa2/$profile"
  cmp "aa/$profile" "ab/$profile"
  echo "$profile source move, zero-based offsets"
  sample=$profile
  if [ "$profile" = release ]; then sample=release-image; fi
  readelf -SW "aa/$sample" > sections
  readelf -SW "ba/$sample" > moved
  cmp sections moved
  code=0
  cmp -l "aa/$sample" "ba/$sample" > changes || code=$?
  test "$code" = 1
  # cmp uses one-based decimal positions. readelf gives hexadecimal file offsets.
  # Every changed read-only byte must be the final a -> b in a full
  # source path. The linker may retain multiple copies, including spans
  # in source locations and default package lookup paths.
  grep -aobF "$PWD/src-a" "aa/$sample" > paths
  awk -v source="$PWD/src-a" '
    # Numeric conversion of "0x..." varies between awk versions.
    function hex(text,    i, n, digit) {
      for (i = 1; i <= length(text); i++) {
        digit = index("0123456789abcdef", tolower(substr(text, i, 1)))
        if (!digit) exit 1
        n = 16 * n + digit - 1
      }
      return n
    }
    FILENAME == ARGV[1] {
      if (sub(/^ *\[ *[0-9]+\] +/, "") && $2 != "NOBITS" && $1 ~ /^\./) {
        start[$1] = hex($4)
        end[$1] = start[$1] + hex($5)
      }
      next
    }
    FILENAME == ARGV[2] {
      begin = $1 + 0
      offset = begin + length(source) - 1
      if (begin >= start[".rodata"] && offset < end[".rodata"]) {
        required[offset] = 1
        paths++
      }
      next
    }
    {
      offset = $1 - 1
      for (s in start) {
        if (offset >= start[s] && offset < end[s]) {
          if (!count[s]++) printf "%s first difference 0x%x\n", s, offset
          if (s == ".rodata" && (!(offset in required) || $2 != "141" || $3 != "142")) exit 1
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
      if (!paths || count[".rodata"] != paths) exit 1
    }
  ' sections paths changes
  cat paths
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

# The producer changes on relocation. The checked program and load plan must match.
node "$root/test/baseline/linux/project.mjs"
