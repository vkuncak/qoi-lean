#!/usr/bin/env python3
"""Benchmark native QOI codecs and compare their output byte for byte."""

import argparse
import os
from pathlib import Path
from random import Random
from subprocess import check_output
from tempfile import TemporaryDirectory


def fixtures(width, height):
    yield "flat RGB", 3, bytes((0, 0, 0)) * (width * height)

    pixels = bytearray()
    for y in range(height):
        for x in range(width):
            level = (x // 3 + y // 2) % 256
            pixels.extend((level, level, (level + (y // 32) % 5) % 256))
    yield "gradient RGB", 3, pixels

    palette = [(32, 61, 85, 255), (37, 67, 92, 255), (214, 180, 77, 160),
               (16, 43, 86, 0), (240, 233, 186, 255), (192, 200, 196, 240)]
    pixels = bytearray()
    for y in range(height):
        for x in range(width):
            index = (x // 7 + y // 11 + (x // 47) * (y // 53)) % len(palette)
            pixels.extend(palette[index])
    yield "palette RGBA", 4, pixels

    yield "noise RGBA", 4, Random(45793).randbytes(width * height * 4)


def run(binary, inputs, temp, label):
    encoded, decoded = (temp / f"{label}.{extension}" for extension in ("qoi", "raw"))
    times = check_output([str(binary), *inputs, str(encoded), str(decoded)], text=True)
    encode_nanos, decode_nanos = map(int, times.split())
    return encoded.read_bytes(), decoded.read_bytes(), encode_nanos, decode_nanos


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=Path(".lake/build/bin/qoi-bench"))
    parser.add_argument("--reference", type=Path, default=Path(".lake/build/bin/qoi-bench-c"))
    parser.add_argument("--iterations", type=int, default=7)
    parser.add_argument("--width", type=int, default=1024)
    parser.add_argument("--height", type=int, default=768)
    args = parser.parse_args()
    if not 1 <= args.width <= 8192 or not 1 <= args.height <= 8192 or args.iterations < 1:
        parser.error("dimensions must be 1–8192 and iterations must be positive")

    def rate(size, ns):
        return size * args.iterations * 1_000 / ns

    rows = [
        "## QOI codec benchmark",
        "",
        f"{args.width} × {args.height}, {args.iterations} timed iterations after one warmup.",
        "Throughput is in MB/s of raw pixels. Higher is faster.",
        "",
        "| Fixture | QOI bytes | Lean encode | C encode | Lean decode | C decode |",
        "| --- | ---: | ---: | ---: | ---: | ---: |",
    ]
    with TemporaryDirectory() as name:
        temp = Path(name)
        raw_path = temp / "input.raw"
        for label, channels, raw in fixtures(args.width, args.height):
            raw_path.write_bytes(raw)
            inputs = list(map(str, (raw_path, args.width, args.height, channels, args.iterations)))
            c_encoded, c_decoded, c_encode, c_decode = run(args.reference, inputs, temp, "c")
            lean_encoded, lean_decoded, lean_encode, lean_decode = run(args.lean, inputs, temp, "lean")
            if lean_encoded != c_encoded:
                raise SystemExit(f"{label}: Lean and C encoded files differ")
            if lean_decoded != raw or c_decoded != raw:
                raise SystemExit(f"{label}: decoded pixels differ from the input")
            rates = [rate(len(raw), nanos) for nanos in (lean_encode, c_encode, lean_decode, c_decode)]
            rows.append(f"| {label} | {len(lean_encoded):,} | " +
                        " | ".join(f"{value:.1f}" for value in rates) + " |")

    report = "\n".join(rows) + "\n"
    print(report, end="")
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
            summary.write(report)


if __name__ == "__main__":
    main()
