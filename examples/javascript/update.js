export function update(start, delta) {
    const box = { value: start };
    const alias = box;
    alias.value += delta;
    return box.value;
}
