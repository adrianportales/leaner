import { odd } from "./odd.js";
export { odd };
function smaller(n) { return n - 1; }
export function even(n) { return n === 0 || odd(smaller(n)); }
