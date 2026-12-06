#!/usr/bin/env python3
"""Benchmark native QOI codecs and compare their output byte for byte."""

import argparse
import os
from filecmp import cmp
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
    return encoded, decoded, encode_nanos, decode_nanos


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=Path(".lake/build/bin/qoi-bench"))
    parser.add_argument("--fast", type=Path, default=Path(".lake/build/bin/qoi-bench-fast"))
    parser.add_argument("--reference", type=Path, default=Path(".lake/build/bin/qoi-bench-c"))
    parser.add_argument("--iterations", type=int, default=7)
    parser.add_argument("--width", type=int, default=1024)
    parser.add_argument("--height", type=int, default=768)
    args = parser.parse_args()
    if not 1 <= args.width <= 8192 or not 1 <= args.height <= 8192 or args.iterations < 1:
        parser.error("dimensions must be 1–8192 and iterations must be positive")

    def rate(size, ns):
        return size * args.iterations * 1_000 / ns

    intro = [
        "## QOI codec benchmark",
        "",
        f"{args.width} × {args.height}, {args.iterations} timed iterations after one warmup.",
        "Throughput is in MB/s of raw pixels. Higher is faster.",
        "Speedup is optimized Lean throughput divided by baseline Lean throughput.",
        "",
    ]
    encode_rows = [
        "### Encode",
        "",
        "| Fixture | QOI bytes | Baseline Lean | Optimized Lean | C reference | Speedup |",
        "| --- | ---: | ---: | ---: | ---: | ---: |",
    ]
    decode_rows = [
        "### Decode",
        "",
        "| Fixture | Baseline Lean | Optimized Lean | C reference | Speedup |",
        "| --- | ---: | ---: | ---: | ---: |",
    ]
    with TemporaryDirectory() as name:
        temp = Path(name)
        for label, channels, raw in fixtures(args.width, args.height):
            fixture_dir = temp / label
            fixture_dir.mkdir()
            raw_path = fixture_dir / "input.raw"
            raw_path.write_bytes(raw)
            inputs = list(map(str, (raw_path, args.width, args.height, channels, args.iterations)))
            c_encoded, c_decoded, c_encode, c_decode = run(args.reference, inputs, fixture_dir, "c")
            if not cmp(c_decoded, raw_path, shallow=False):
                raise SystemExit(f"{label}: C reference decoded pixels differ from the input")

            lean_times = []
            for version, binary in (("baseline", args.lean), ("optimized", args.fast)):
                encoded, decoded, encode_ns, decode_ns = run(binary, inputs, fixture_dir, version)
                if not cmp(encoded, c_encoded, shallow=False):
                    raise SystemExit(f"{label}: {version} Lean encoded file differs from C")
                if not cmp(decoded, raw_path, shallow=False):
                    raise SystemExit(f"{label}: {version} Lean decoded pixels differ from the input")
                lean_times.append((encode_ns, decode_ns))

            (lean_encode, lean_decode), (fast_encode, fast_decode) = lean_times
            enc_rates = [rate(len(raw), nanos) for nanos in (lean_encode, fast_encode, c_encode)]
            dec_rates = [rate(len(raw), nanos) for nanos in (lean_decode, fast_decode, c_decode)]
            encode_rows.append(
                f"| {label} | {c_encoded.stat().st_size:,} | "
                + " | ".join(f"{value:.1f}" for value in enc_rates)
                + f" | {lean_encode / fast_encode:.2f}× |"
            )
            decode_rows.append(
                f"| {label} | "
                + " | ".join(f"{value:.1f}" for value in dec_rates)
                + f" | {lean_decode / fast_decode:.2f}× |"
            )

    report = "\n".join([*intro, *encode_rows, "", *decode_rows]) + "\n"
    print(report, end="")
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
            summary.write(report)


if __name__ == "__main__":
    main()
