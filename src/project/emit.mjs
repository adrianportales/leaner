// The project entry point consumes only a W06 request and trusted tools.
// No project-controlled compiler plugins, transforms or program execution.
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { loadCompiler, createProject } from './host.mjs';
import { collectFacts } from './facts.mjs';
import { captureWrites, decideAdmission } from './outputs.mjs';
import { decodeRequest } from './protocol.mjs';

export function projectCompiler(packageDir) {
  const digest = createHash('sha256');
  for (const file of ['decode.mjs', 'emit.mjs', 'facts.mjs', 'host.mjs', 'outputs.mjs', 'protocol.mjs', 'worker.mjs']) {
    const bytes = readFileSync(new URL(file, import.meta.url));
    digest.update(file + '\n' + createHash('sha256').update(bytes).digest('hex') + '\n');
  }
  return loadCompiler(packageDir, digest.digest('hex'));
}

export function captureProject(compiler, text) {
  const { request, snapshot, mode } = decodeRequest(text);
  const { ts, tools } = compiler;
  const { program, options, edges, probes, configDiagnostics } = createProject(compiler, snapshot.payload, mode);
  const { emitDiagnostics, ...writes } = captureWrites(ts, program, snapshot.payload);
  const collected = collectFacts(ts, program, configDiagnostics, emitDiagnostics);
  const facts = { ...collected, mode, options, edges, probes };
  const bundle = {
    ...writes, mode, compiler: tools.compiler, blockers: decideAdmission(writes, facts),
  };
  return { producer: tools.adapter, request, snapshot: snapshot.request, facts, bundle };
}
