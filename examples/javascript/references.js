export function twice(start) {
    let n = start;
    const bump = () => ++n;
    bump();
    return bump();
}

export function readAfterThrow(start) {
    const box = { value: start };
    const alias = box;
    try {
        alias.value++;
        throw 0n;
    } catch {
        return box.value;
    }
}

export function replaceReturn(start) {
    try {
        return 4n;
    } finally {
        throw start;
    }
}
