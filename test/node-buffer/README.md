# Node.js integer read assertions

Run `npm run test:node-buffer` from the repository root with the project
dependencies installed and Lean and Lake on PATH. The same test runs in
`npm test`. It needs no network connection or Node.js source checkout.

The [test](../node-buffer.test.mjs) replays all 42 numeric assertions from
[signed reads](https://github.com/nodejs/node/blob/48726ac59b20fe3a64eb68e9e15134a65f10e120/test/parallel/test-buffer-readint.js)
and all 30 from
[unsigned reads](https://github.com/nodejs/node/blob/48726ac59b20fe3a64eb68e9e15134a65f10e120/test/parallel/test-buffer-readuint.js)
in Node.js v22.13.0. Each row in [assertions.json](assertions.json) records
the source line, method, buffer bytes in hex, offset, width in bytes and
expected integer. The two checks use the same upstream expected value.

1. The installed Node.js calls the original Buffer method on the recorded bytes.
2. Leaner translates [readers.ts](readers.ts) into Lean. For each assertion
   the Lean kernel checks the result of the generated function on the
   selected bytes using `by decide`.

The [extractor](extract.mjs) derives 22 arithmetic functions from
[Node's implementation](https://github.com/nodejs/node/blob/48726ac59b20fe3a64eb68e9e15134a65f10e120/lib/internal/buffer.js).
It maps in-bounds byte loads to numeric parameters in read order, replaces
fixed powers of two with exact constants and adds TypeScript signatures.
The test selects a function by signedness, byte width and endianness.
For instance, the signed test on line 54 expects `-1` for the byte `ff`.

These are derived cases. The original CommonJS test harness, Buffer storage,
method dispatch, default offsets and exceptions are outside the Lean check.
This gives evidence for these generated definitions on specific inputs.
It leaves whole-file Node conformance and compiler correctness open.

## Reproduce the fixtures

Use the [offline cache layout](../corpus/README.md#check-a-separately-supplied-cache).
Under `target/corpus-cache/nodejs/node/48726ac59b20fe3a64eb68e9e15134a65f10e120/`
place the original Git blobs for the two tests and implementation linked
above, plus [LICENSE](https://github.com/nodejs/node/blob/48726ac59b20fe3a64eb68e9e15134a65f10e120/LICENSE).
Preserve filenames, directories and line endings.

```sh
node test/node-buffer/extract.mjs target/corpus-cache
```

This command checks the source hashes, reconstructs the fixtures and
compares them byte for byte. It reads the upstream files as data. Add
`--write` to regenerate the snapshots and [license notices](NOTICE.txt).
Review any changes before updating the digests in the test. The W03
inventory and its original reference controls remain separate.
