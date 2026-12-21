export function factorial(n) {
    let result = 1n;
    while (n > 0n) {
        result *= n;
        n--;
    }
    return result;
}
