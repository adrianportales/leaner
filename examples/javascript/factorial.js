export function fact(n) {
    if (n) return n * fact(n - 1n);
    else return 1n;
}
