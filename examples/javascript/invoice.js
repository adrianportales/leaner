function product(count, rate) {
    return count * rate;
}

export function invoice(quantity, unitPrice) {
    return product(quantity, unitPrice + 1n);
}
