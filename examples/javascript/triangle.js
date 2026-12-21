export function triangle(count) {
    let total = 0n;
    while (count > 0n) {
        total += count;
        --count;
    }
    return total;
}
