import scale, { fee as base } from "./lib/api.js";
export { base };
export function invoice(quantity, unitPrice) {
    return scale(quantity * unitPrice) + base;
}
