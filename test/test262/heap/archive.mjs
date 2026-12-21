// Read one fixed codeload archive only. Never extract files or interpret
// paths from a user-supplied tarball. Check the compressed bytes first.
import assert from 'node:assert/strict';
import { lstatSync, readFileSync } from 'node:fs';
import { gunzipSync } from 'node:zlib';
import { sha256 } from '../../baseline/observe.mjs';
import sources from '../../corpus/sources.json' with { type: 'json' };
import { cases, dependencies, revision } from './selection.mjs';

export const archiveSha256 = '4ef1fdd137c0d940239a45bd70e9f181bbdde4ee161854d4c3fcd216c28deecc';
const compressedSize = 9_684_143;
const expandedSize = 136_314_880;

export function readArchive(filename) {
  const stat = lstatSync(filename);
  assert.ok(stat.isFile() && stat.size === compressedSize, 'wrong archive type or size');
  const compressed = readFileSync(filename);
  assert.equal(sha256(compressed), archiveSha256, 'wrong Test262 archive digest');
  const tar = gunzipSync(compressed, { maxOutputLength: expandedSize });
  assert.equal(tar.length, expandedSize);
  const root = 'test262-' + revision + '/';
  const files = new Map();
  // Git wrote ustar names with a separate directory prefix, one global
  // commit record and ten PAX path records for unusually long names.
  let extended;
  for (let i = 0; tar[i];) {
    const field = (pos, width) => tar.toString('utf8', i + pos, i + pos + width).split('\0')[0];
    const size = Number.parseInt(field(124, 12), 8);
    const type = field(156, 1);
    const prefix = field(345, 155);
    const short = (prefix ? prefix + '/' : '') + field(0, 100);
    const bytes = tar.subarray(i + 512, i + 512 + size);
    i += 512 + Math.ceil(size / 512) * 512;
    if (type === 'g') {
      assert.equal(bytes.toString(), '52 comment=' + revision + '\n');
    } else if (type === 'x') {
      extended = /^\d+ path=(.+)\n$/.exec(bytes.toString())?.[1];
      assert.ok(extended);
    } else if (type === '0') {
      const name = extended || short;
      extended = undefined;
      assert.ok(name.startsWith(root) && !files.has(name.slice(root.length)));
      files.set(name.slice(root.length), bytes);
    } else {
      assert.equal(type, '5');
    }
  }
  assert.equal(files.size, 57_511);
  for (const [path, hash] of Object.entries({ ...sources.Test262.files, ...dependencies })) {
    assert.equal(sha256(files.get(path)), hash, path);
  }
  for (const row of cases) assert.equal(sha256(files.get(row.path)), row.sha256, row.path);
  return files;
}
