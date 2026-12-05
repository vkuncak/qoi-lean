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

## Benchmark

```sh
lake build qoi-bench
cc -O3 -std=c99 -Wall -Wextra bench/reference_driver.c -o .lake/build/bin/qoi-bench-c
python3 bench/run.py
```

The benchmark compares the native Lean executable with the vendored
[QOI C reference](bench/reference/README.md) on four deterministic RGB and
RGBA fixtures. Each executable warms up once and times encoding and decoding
in memory. The runner requires byte-identical encoded files and verifies both
decoded buffers against the original pixels. GitHub Actions adds the throughput
table to its run summary. Throughput varies by machine and does not gate CI.
