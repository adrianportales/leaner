import bump, { count, original, first, uninitialized } from './barrel.mjs';
import * as api from './barrel.mjs';
import * as base from './base.mjs';

export function early() { return 5; }
export function readLater() { return later; }
const later = 12;
export { default as inc } from './barrel.mjs';

export function bindings() {
  const before = count;
  const after = bump();
  return [before, after, count, original, first, uninitialized, api.view.count, globalThis.log].join();
}

export function identity() {
  return api.view === base && api.again === base && api.inc === bump &&
    !('conflict' in api) && Object.getPrototypeOf(base) === null &&
    !Object.isExtensible(base) && Object.isSealed(base) && !Object.isFrozen(base);
}

export function write() {
  try { count = 7; } catch (e) { return e.name; }
}

export function properties() {
  return JSON.stringify([Object.keys(base), Object.getOwnPropertyDescriptor(base, 'count'),
    Object.prototype.toString.call(base), Reflect.set(base, 'count', 5),
    Reflect.deleteProperty(base, 'count'), Reflect.defineProperty(base, 'count', { value: count }),
    Reflect.defineProperty(base, 'count', { writable: false }), Reflect.setPrototypeOf(base, {})]);
}

export function metadata() {
  return base.meta !== import.meta && Object.getPrototypeOf(import.meta) === null &&
    typeof import.meta.url === 'string' && import.meta === import.meta && base.sameMeta();
}

export function source() { return base.inc.toString(); }
export default () => count;
