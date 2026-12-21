import * as view from './base.mjs';
import { count, inc } from './base.mjs';
export { count, inc, view as again };
export const conflict = 1;
globalThis.log = (globalThis.log || '') + 'R';
