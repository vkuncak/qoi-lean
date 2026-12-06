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

## Implementations

| Sources | Entry points | Verification |
| --- | --- | --- |
| [Baseline](QOI/Baseline/) | `QOI.encode`, `QOI.decode` | Original byte-for-byte round trip |
| [Fast](QOI/Fast/) | `QOI.Fast.encode`, `QOI.Fast.decode` | Both functions agree with the baseline |
| [Indexed encoder](QOI/Experiments/Indexed.lean) | `QOI.Experiments.encodeIndexed` | Bounds and buffer lemmas, with codestream comparison in tests |
| [Staged encoder](QOI/Experiments/Staged.lean) | `QOI.Experiments.encodeStaged` | Bounds and buffer lemmas, with codestream comparison in tests |

Import `QOI` for the baseline, `QOI.Fast` for the verified optimized codec,
or `QOI.Experiments` for the encoder experiments. The experiments use
`QOI.Fast.decode` when benchmarked. Each encoder takes the same `QOI.Image`
input, and all four Lean versions use Lean's standard array and byte-array
primitives.

The fast loops use packed `UInt32` pixels, machine-word cursors, and a
64-entry color cache. The fast decoder uses indexed writes into an exact-size
buffer. The indexed encoder preallocates an output buffer. The staged encoder
reuses a 4 KiB buffer and copies its filled prefix into the output in batches.

## Benchmark

```sh
lake build qoi-bench qoi-bench-fast qoi-bench-indexed qoi-bench-staged
cc -O3 -std=c99 -Wall -Wextra bench/reference_driver.c -o .lake/build/bin/qoi-bench-c
python3 bench/run.py --indexed .lake/build/bin/qoi-bench-indexed \
  --staged .lake/build/bin/qoi-bench-staged
```

The benchmark times in-memory encoding and decoding on four deterministic
RGB and RGBA fixtures. It compares each encoded file byte for byte with the
vendored C reference and checks that both Lean and C recover the input pixels.
GitHub Actions runs all four Lean levels and publishes throughput in the run
summary. [Vendored C snapshot](bench/reference/README.md)

The [performance notes](docs/performance.md) cover the workload differences,
generated C, compiler effects, proof boundaries, and measurements from the
separate native-code probes.
