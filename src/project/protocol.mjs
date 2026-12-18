import { createHash } from 'node:crypto';
import { decodeSnapshot } from './decode.mjs';

const hash = text => createHash('sha256').update(text).digest('hex');
const maxFrame = 16 * 1024 * 1024;
export const maxRequest = 1048576 + 1024;

function frame(family, producer, request, dependencies, payload) {
  const raw = JSON.stringify(payload);
  const digest = hash(raw);
  const length = String(Buffer.byteLength(raw));
  return { dependencies, digest, family, length, major: '1', minor: '0', payload, producer, request };
}

function checkRequest(snapshot, mode) {
  if (typeof mode !== 'string' || !/^[a-zA-Z]{1,32}$/.test(mode)) throw new Error('Invalid build mode');
  const producer = snapshot.payload.tools.adapter;
  const doc = frame('ProjectCheck', producer, '', [snapshot.request], { mode, snapshot });
  doc.request = hash('ProjectCheck/1.0\n' + producer + '\n' + doc.digest);
  return JSON.stringify(doc);
}

export function encodeRequest(snapshotBytes, mode) {
  return checkRequest(decodeSnapshot(snapshotBytes), mode);
}

export function decodeRequest(text) {
  if (typeof text !== 'string' || text.length > maxRequest || /[^!-~]|\\/.test(text)) {
    throw new Error('Invalid ProjectCheck framing');
  }
  // A valid W05 snapshot uses no brackets in strings. Bound nesting
  // before reconstructing the request to catch duplicate or unknown keys.
  let depth = 0;
  for (const c of text) {
    if (c === '{' || c === '[') depth++;
    if (c === '}' || c === ']') depth--;
    if (depth < 0 || depth > 10) throw new Error('Invalid ProjectCheck nesting');
  }
  const { payload: { mode, snapshot }, request } = JSON.parse(text);
  const input = decodeSnapshot(Buffer.from(JSON.stringify(snapshot)));
  if (checkRequest(input, mode) !== text) throw new Error('Inconsistent ProjectCheck');
  return { mode, snapshot: input, request };
}

// Field names come from the adapter, never from a user-supplied identifier.
// Encode JS text as UTF-16 units, including isolated surrogates. Other strings
// are ASCII tags, IDs, paths and opaque hex. Offsets and codes use decimal.
const textFields = new Set(['message', 'name', 'names', 'raw', 'text', 'type', 'contextualType', 'string']);
function canonical(v, field = '', depth = 0) {
  if (depth > 48) throw new Error('Project evidence nesting limit');
  if (typeof v === 'string') {
    if (textFields.has(field) || /[^!-\x7e]|["\\]/.test(v)) {
      return { utf16: Buffer.from(v, 'utf16le').swap16().toString('hex') };
    }
    return v;
  }
  if (v === null || typeof v === 'boolean') return v;
  if (Number.isSafeInteger(v) && v >= 0) return String(v);
  if (Array.isArray(v)) return v.map(item => canonical(item, field, depth + 1));
  if (typeof v !== 'object' || Object.getPrototypeOf(v) !== Object.prototype) {
    throw new Error('Unexpected project evidence value in ' + field);
  }
  const obj = {};
  for (const key of Object.keys(v).sort()) {
    if (!/^[a-zA-Z][a-zA-Z0-9]*$/.test(key)) throw new Error('Unexpected evidence key');
    obj[key] = canonical(v[key], key, depth + 1);
  }
  return obj;
}

export function encodeResponse({ producer, request, snapshot, facts, bundle }) {
  const front = frame('FrontendFacts', producer, request, [snapshot], canonical(facts));
  const emit = frame('EmitBundle', producer, request, [snapshot, front.digest], canonical(bundle));
  const lines = [front, emit].map(doc => JSON.stringify(doc));
  if (lines.some(line => line.length > maxFrame)) throw new Error('Project evidence size limit');
  return lines.join('\n');
}
