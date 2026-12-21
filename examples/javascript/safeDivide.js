export function safeDivide(numerator, denominator) {
    if (denominator === 0n) {
        return 0n;
    }
    return numerator / denominator;
}
