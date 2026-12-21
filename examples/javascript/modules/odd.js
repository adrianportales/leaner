import { even } from "./even.js";
const smaller = n => n - 1;
export const odd = n => n !== 0 && even(smaller(n));
