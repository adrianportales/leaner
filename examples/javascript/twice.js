export function twice(start) {
    let n = start;
    const bump = () => ++n;
    bump();
    return bump();
}
