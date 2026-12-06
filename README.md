# QOI in Lean 4

A QOI codec for packed RGB and RGBA byte arrays. It follows the Bolts
encoder's dimension bounds (1 through 8192 in each direction), opcode
selection, modulo-256 deltas, and sRGB header. The decoder follows the
reference cache semantics on RUN, including a run of the initial opaque
black pixel. It checks the end marker and requires chunks to describe
exactly the advertised number of pixels.

`QOI.encode` accepts a header and packed pixels and returns QOI file bytes.
`QOI.decode` accepts QOI file bytes and returns the header and packed pixels.

```sh
lake build
lake env lean --run Test.lean
```

## Round-trip theorem

For every valid image, decoding the result of encoding returns the same
header and the original packed pixel bytes. Lean checks this theorem for
the public functions used by the native benchmark.

```lean
theorem QOI.decode_encode (img : QOI.Image) (valid : img.Valid) :
    (QOI.encode img >>= QOI.decode) = some img
```

Validity requires the Bolts dimension and channel bounds and exactly
`width * height * channels` input bytes. The CI test verifies that the
theorem depends only on Lean's standard foundational axioms.

## Optimized codec

Import `QOI.Fast` to use `QOI.Fast.encode` and `QOI.Fast.decode` with the
same inputs and results. Lean proves each function equals its baseline
counterpart and checks the resulting `QOI.Fast.decode_encode` theorem.
The optimized sources are in [`QOI/Fast/`](QOI/Fast/).

The vendored C encoder keeps a packed pixel, machine-word cursors, and
a fixed 64-entry color table. The original Lean-generated C allocates
pixel records and performs boxed cursor arithmetic and checked byte
reads in its inner loops. The optimized Lean loops use packed `UInt32`
pixels, unboxed `USize` cursors, a `Vector UInt32 64` cache, and
`ByteArray.uget` with bounds proved from the loop invariants. The encoder also
uses a packed color hash and keeps literal emission out of the common RUN
and INDEX paths. The decoder allocates an exact-size
byte buffer and uses indexed writes. Inputs too short to account for the
advertised pixels use the baseline decoder without that eager allocation.
After a native build, compare `.lake/build/ir/QOI.c` with
`.lake/build/ir/QOI/Fast/Encode.c` and `Decode.c`.

The optimized codec uses Lean's built-in array and byte-array primitives.
The design draws on [lean-zip's packed loops](https://github.com/kim-em/lean-zip/blob/2f7a63f38195bc667a926881b55d10c9f8a88eeb/Zip/Native/Deflate.lean#L2265)
and [indexed output buffer](https://github.com/kim-em/lean-zip/blob/2f7a63f38195bc667a926881b55d10c9f8a88eeb/Zip/Native/InflateFast.lean#L788).

## Benchmark

```sh
lake build qoi-bench qoi-bench-fast
cc -O3 -std=c99 -Wall -Wextra bench/reference_driver.c -o .lake/build/bin/qoi-bench-c
python3 bench/run.py
```

The benchmark compares both native Lean executables with the vendored
[QOI C reference](bench/reference/README.md) on four deterministic RGB and
RGBA fixtures. Each executable warms up once and times encoding and decoding
in memory. The runner requires byte-identical encoded files and verifies both
decoded Lean and C buffers against the original pixels. GitHub Actions adds
the throughput and speedup tables to its run summary. Throughput varies by
machine and does not gate CI.
