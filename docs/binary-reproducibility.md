# Windows release CLI reproducibility

The [M0 baseline](baseline.md) compares the installed executable digest
separately from the compatibility results. On one Windows x64 host, repeated
installs varied in linker metadata even with the **same** source path.
Moving the source also changed a string used at runtime. Keep recording raw
hashes. Ignoring path bytes would hide a difference in checker lookup.
See the [Linux debug and release study](linux-binary-reproducibility.md)
for the corresponding ELF measurements.

## Six clean release installs

Measured on 2026-12-16 at `0edf3e648f8d354c28db7334cd85d8a5409cb162`
with Windows 10.0.26300, Rust 1.99.1 (`58cf8f9c3`, `x86_64-pc-windows-msvc`),
Cargo 1.99.1 (`5f94df478`), MSVC 14.52, SDK 10.0.26100.0,
Node 24.21.0 and TypeScript 5.9.3. Each run used a fresh target and install
directory. The source copies differed only in the directory name.

| Run | Source | Link option | Installed `leaner.exe` SHA-256 |
| --- | --- | --- | --- |
| aa | src-a | default | `f5441bbd9b697afe3924e571457e1a9e51ee82aff00904a6cabd647c41dc5bc2` |
| ac | src-a | default | `9b4c3f5b67112d7b6cb16b58bb8feb952548980e9db2a5d30d154dd76120b4df` |
| bb | src-b | default | `fc48142daf5a18bbc44e1d8d5aa2b5267b0598ed995684e8abd732ad231390f1` |
| ad | src-a | `/Brepro` | `2a29d219490b4ff5f7bca8d0229afec212c7ac3d236322ff6f2f756adaa341e1` |
| ae | src-a | `/Brepro` | `2a29d219490b4ff5f7bca8d0229afec212c7ac3d236322ff6f2f756adaa341e1` |
| bf | src-b | `/Brepro` | `fcd147b2afaace14307704a23154c92e9ee38b0885229852d4c7d7984caf6cb7` |

All six files were 1,382,912 bytes. Comparing every byte gave these results.

- **aa → ac** changed 24 bytes in the PE file header timestamp, timestamps
  of three debug entries and the CodeView GUID for `leaner.pdb`.
- **aa → bb** changed 25 bytes. The only additional difference was `a` → `b`
  at file offset `0xFEFF0` in the embedded absolute source path.
- **ad → ae** matched exactly. **ad → bf** changed 69 bytes. One was the same
  path byte. The other 68 were in five timestamp fields, the CodeView GUID
  and the new `repro` debug record.

[The checker](../src/check.rs) uses `CARGO_MANIFEST_DIR` to find TypeScript
when `LEANER_TYPESCRIPT` is absent. Each install reported `CLI_TYPESCRIPT`
(exit 2) at its own missing package path, then matched the Quota output
(exit 0) with an explicit checker. The linker switch was experimental.
The default build and lookup behavior remain unchanged.

## Replay

Start in a fresh checkout with the locked dependencies available
(`npm ci --ignore-scripts` and `cargo fetch --locked`). Run from the repository
root in a separate Visual Studio x64 Developer PowerShell session without
custom Rust flags or compiler wrappers. The script sets session variables.
The run ID selects the source by its first letter and target by its second.

```powershell
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
foreach ($src in 'src-a', 'src-b') {
  $dir = New-Item -ItemType Directory -Path "target\$src"
  Copy-Item -Path src,Leaner,Cargo.lock,Cargo.toml,lean-toolchain -Destination $dir -Recurse
}
$runs = 'aa', 'ac', 'bb', 'ad', 'ae', 'bf'
foreach ($id in $runs) {
  if ($id -eq 'ad') { $env:RUSTFLAGS = '-C link-arg=/Brepro' }
  $env:CARGO_TARGET_DIR = Join-Path $PWD ('target\obj-' + $id[1])
  Push-Location ('target\src-' + $id[0])
  try {
    cargo install --locked --offline --path . --root "../install-$id"
    if ($LASTEXITCODE) { throw "Install failed for $id" }
  } finally { Pop-Location }
}

$checker = (Resolve-Path node_modules\typescript).Path
foreach ($id in $runs) {
  $exe = "target\install-$id\bin\leaner.exe"
  Get-FileHash $exe
  dumpbin.exe /headers $exe
  if ($LASTEXITCODE) { throw "Inspection failed for $id" }
  $env:LEANER_TYPESCRIPT = $null
  & $exe --json --namespace Quota --check examples/Quota.ts -o examples/Quota.lean
  if ($LASTEXITCODE -ne 2) { throw "Unexpected fallback result for $id" }
  $env:LEANER_TYPESCRIPT = $checker
  & $exe --json --namespace Quota --check examples/Quota.ts -o examples/Quota.lean
  if ($LASTEXITCODE) { throw "Quota mismatch for $id" }
}
fc.exe /b target\install-aa\bin\leaner.exe target\install-ac\bin\leaner.exe
fc.exe /b target\install-aa\bin\leaner.exe target\install-bb\bin\leaner.exe
fc.exe /b target\install-ad\bin\leaner.exe target\install-ae\bin\leaner.exe
fc.exe /b target\install-ad\bin\leaner.exe target\install-bf\bin\leaner.exe
```

Inspect the fallback diagnostic code and directory, then match `fc.exe`
offsets against `dumpbin` headers and debug records. `fc.exe` exits 1 for
differences. Expect the digests to vary with the path and build time.
Changing path length can also shift offsets.
These measurements cover one toolchain, shared caches and equal-length paths.
Debug builds, other hosts and translation correctness remain outside this test.
