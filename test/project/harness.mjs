import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { captureProject, projectCompiler } from '../../src/project/emit.mjs';
import { encodeRequest, encodeResponse } from '../../src/project/protocol.mjs';

export const compiler = projectCompiler(fileURLToPath(new URL('../../node_modules/typescript', import.meta.url)));
export const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const units = text => Buffer.from(text, 'utf16le').swap16().toString('hex');

// Independent W05 writer for the on-disk reference inputs. The Rust tests
// independently drive the actual snapshot producer through the worker.
export function snapshot({ files, roots, edges, probes = [], kinds = {} }, tools = compiler.tools, producer = hash('W06 test')) {
  const payload = {
    aliases: [], case: 'sensitive', configs: [],
    edges: edges.map(e => ({ from: e.from, specifier: units(e.specifier), to: e.to })),
    entry: roots[0], environment: [],
    files: Object.keys(files).sort().map(path => ({
      bytes: Buffer.from(files[path]).toString('hex'), digest: hash(files[path]),
      encoding: files[path].startsWith('\ufeff') ? 'utf8-bom' : 'utf8', kind: kinds[path] ?? 'module', path,
    })),
    probes, profile: 'ts5.9.3-strict-es2022-esnext-bundler', roots, runtime: [], symlinks: 'reject', tools,
  };
  const bytes = JSON.stringify(payload);
  const digest = hash(bytes);
  return Buffer.from(JSON.stringify({
    dependencies: [tools.adapter, tools.compiler, tools.host, ...tools.libraries.map(l => l.digest)],
    digest, family: 'ProjectSnapshot', length: String(bytes.length), major: '1', minor: '0',
    payload, producer, request: hash('ProjectSnapshot/1.0\n' + producer + '\n' + digest),
  }));
}

export function run(item) {
  const wire = snapshot(item);
  const request = encodeRequest(wire, item.mode);
  const capture = captureProject(compiler, request);
  const frames = encodeResponse(capture).split('\n').map(line => JSON.parse(line));
  assert.deepEqual(frames.map(f => f.family), ['FrontendFacts', 'EmitBundle']);
  for (const frame of frames) {
    const bytes = JSON.stringify(frame.payload);
    assert.equal(frame.digest, hash(bytes));
    assert.equal(frame.length, String(Buffer.byteLength(bytes)));
    assert.equal(frame.request, JSON.parse(request).request);
  }
  assert.equal(frames[1].dependencies[1], frames[0].digest);
  return capture;
}
