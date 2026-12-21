export * from './base.mjs';
export { default as original } from './base.mjs';
export * as view from './base.mjs';
export const conflict = 1;
globalThis.log = (globalThis.log || '') + 'L';
