// This cycle runs before the entry's let and const initializers.
import { early, readLater } from './main.mjs';
export const first = early();
export let uninitialized;
try {
  readLater();
} catch (e) {
  uninitialized = e.name;
}
export let count = 0;
export { count as "10", count as "2", count as "λ" };
export function inc() { return ++count; }
export default count;
export const meta = import.meta;
export const sameMeta = () => meta === import.meta;
