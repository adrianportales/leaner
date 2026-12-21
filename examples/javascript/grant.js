export function grant(available, requested) {
    if (available <= 0n || requested <= 0n)
        return 0n;
    return requested <= available ? requested : available;
}
