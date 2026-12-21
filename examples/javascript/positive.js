export function total(x, y, z) {
    let sum = 0n;
    for (const amount of [x, y, z]) {
        if (amount > 0n)
            sum += amount;
    }
    return sum;
}
