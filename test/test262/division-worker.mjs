// Passed to Node inside one disposable, network-disabled container. The
// VM context gives global Script semantics. Isolation comes from Docker.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { createContext, Script } from 'node:vm';

assert.equal(process.getuid(), 1000);
assert.deepEqual(Object.keys(process.env), []);
let input = '';
for await (const chunk of process.stdin) input += chunk;
const { scripts, mode } = JSON.parse(input);
assert.equal(scripts.length, 3);
const realm = createContext({});
const run = (script, filename, lineOffset = 0) =>
  new Script(script, { filename, lineOffset }).runInContext(realm, { timeout: 1500 });
let status = 'harness-failure';
try {
  run('globalThis.$262 = { global: globalThis }; globalThis.print = function () {};', 'host');
  run(scripts[0], 'assert.js');
  run(scripts[1], 'sta.js');
  run('assert.sameValue(0, +0); assert.notSameValue(-0, +0); new Test262Error();', 'harness-check');
  status = 'reference-failure';
  run(scripts[2], 'division.js', mode === 'strict' ? -1 : 0);
  status = 'pass';
} catch {
  // Keep the failing phase. Never send arbitrary exception text to the host.
}
console.log(JSON.stringify({
  node: process.version, v8: process.versions.v8, status,
  executedSha256: createHash('sha256').update(scripts[2]).digest('hex'),
}));
