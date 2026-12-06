#!/usr/bin/env python3
"""Benchmark native QOI codecs and compare their output byte for byte."""

import argparse
import os
from filecmp import cmp
from pathlib import Path
from random import Random
from statistics import median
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
    if encode_nanos <= 0 or decode_nanos <= 0:
        raise SystemExit(f"{label}: benchmark returned a nonpositive elapsed time")
    return encoded, decoded, encode_nanos, decode_nanos


def compare_fixture(binaries, reference, inputs, raw_path, repeats, offset):
    fixture_dir = raw_path.parent
    label = fixture_dir.name
    timings = {name: [] for name in binaries}
    order = tuple(binaries)
    for repeat in range(repeats):
        # Rotate each fixture and sample so the same codec need not always run first.
        start = (offset + repeat) % len(order) if repeats > 1 else 0
        with TemporaryDirectory(dir=fixture_dir) as directory:
            encoded_files = {}
            for name in order[start:] + order[:start]:
                encoded, decoded, encode, decode = run(binaries[name], inputs, Path(directory), name)
                if not cmp(decoded, raw_path, shallow=False):
                    raise SystemExit(f"{label}: {name} decoded pixels differ from the input")
                decoded.unlink()
                timings[name].append((encode, decode))
                encoded_files[name] = encoded
            reference_file = encoded_files[reference]
            encoded_size = reference_file.stat().st_size
            for name, encoded in encoded_files.items():
                if name != reference and not cmp(encoded, reference_file, shallow=False):
                    raise SystemExit(f"{label}: {name} encoded file differs from {reference}")
    encode_times = {name: median(encode for encode, _ in samples) for name, samples in timings.items()}
    decode_times = {name: median(decode for _, decode in samples) for name, samples in timings.items()}
    return encoded_size, encode_times, decode_times


def row(columns):
    return "| " + " | ".join(columns) + " |"


def table_header(section, columns):
    return [f"### {section}", "", row(columns), row(["---"] + ["---:"] * (len(columns) - 1))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=Path(".lake/build/bin/qoi-bench"))
    parser.add_argument("--fast", type=Path, default=Path(".lake/build/bin/qoi-bench-fast"))
    parser.add_argument("--reference", type=Path, default=Path(".lake/build/bin/qoi-bench-c"))
    parser.add_argument("--indexed", type=Path, help="experimental indexed-write encoder benchmark")
    parser.add_argument("--staged", type=Path, help="experimental staged-write encoder benchmark")
    parser.add_argument("--fused", type=Path, help="external fused encoder benchmark using the same CLI")
    parser.add_argument("--reference-clang", type=Path, help="optional Clang build of the C benchmark")
    parser.add_argument("--iterations", type=int, default=7)
    parser.add_argument("--repeats", type=int, default=1, help="report the median of this many process runs")
    parser.add_argument("--width", type=int, default=1024)
    parser.add_argument("--height", type=int, default=768)
    args = parser.parse_args()
    if not 1 <= args.width <= 8192 or not 1 <= args.height <= 8192:
        parser.error("dimensions must be 1–8192")
    if args.iterations < 1 or args.repeats < 1:
        parser.error("iterations and repeats must be positive")

    baseline = "Baseline Lean"
    optimized = "Optimized Lean"
    reference = "C reference (cc)" if args.reference_clang else "C reference"
    reference_binaries = {reference: args.reference}
    if args.reference_clang:
        reference_binaries["C reference (Clang)"] = args.reference_clang
    lean_binaries = {baseline: args.lean, optimized: args.fast}
    for name, binary in (("Indexed Lean (exp.)", args.indexed), ("Staged Lean (exp.)", args.staged),
                         ("Fused experiment", args.fused)):
        if binary:
            lean_binaries[name] = binary
    binaries = reference_binaries | lean_binaries
    encoders = [*lean_binaries, *reference_binaries]
    decoders = [baseline, optimized, *reference_binaries]

    def rate(size, ns):
        return size * args.iterations * 1_000 / ns

    intro = [
        "## QOI codec benchmark",
        "",
        f"{args.width} × {args.height}, {args.iterations} timed "
        f"{'iteration' if args.iterations == 1 else 'iterations'} after one warmup.",
        "Throughput is in MB/s of raw pixels. Higher is faster.",
        "Fast speedup is optimized Lean throughput divided by baseline Lean throughput.",
        "",
    ]
    if args.repeats > 1:
        intro.insert(-1, f"Reported rates use the median elapsed time of {args.repeats} process runs.")
    encode_rows = table_header("Encode", ["Fixture", "QOI bytes", *encoders, "Fast speedup"])
    decode_rows = table_header("Decode", ["Fixture", *decoders, "Fast speedup"])
    with TemporaryDirectory() as name:
        temp = Path(name)
        for offset, (label, channels, raw) in enumerate(fixtures(args.width, args.height)):
            fixture_dir = temp / label
            fixture_dir.mkdir()
            raw_path = fixture_dir / "input.raw"
            raw_path.write_bytes(raw)
            inputs = list(map(str, (raw_path, args.width, args.height, channels, args.iterations)))
            size, encode_times, decode_times = compare_fixture(
                binaries, reference, inputs, raw_path, args.repeats, offset
            )
            encode_rows.append(row([
                label, f"{size:,}", *(f"{rate(len(raw), encode_times[name]):.1f}" for name in encoders),
                f"{encode_times[baseline] / encode_times[optimized]:.2f}×",
            ]))
            decode_rows.append(row([
                label, *(f"{rate(len(raw), decode_times[name]):.1f}" for name in decoders),
                f"{decode_times[baseline] / decode_times[optimized]:.2f}×",
            ]))

    report = "\n".join([*intro, *encode_rows, "", *decode_rows]) + "\n"
    print(report, end="")
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
            summary.write(report)


if __name__ == "__main__":
    main()
