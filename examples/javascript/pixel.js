// Four bytes per pixel in a row-major image.
export function pixelOffset(row, column, width) {
    const pixel = row * width + column;
    return 4n * pixel;
}
