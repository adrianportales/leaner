export function divideBy(...divisors) {
    let result = 100n;
    for (const divisor of divisors) {
        result /= divisor;
    }
    return result;
}
