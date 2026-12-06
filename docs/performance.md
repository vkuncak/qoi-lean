# QOI performance and verification

The original verified codec and the optimized Lean codec share the same
public input and output types. The benchmark also exercises two
experimental pure Lean encoders with fixed-size indexed output and page
staging. Both experiments use the verified optimized decoder. The
benchmark validates encoded QOI bytes and decoded pixel bytes before
reporting throughput. [Original codec](../QOI/Baseline/Codec.lean) · [Optimized codec](../QOI/Fast.lean)

## Reproduce the comparison

Build with the repository's Lean toolchain, then build the two C drivers from
the same vendored QOI source. Use GCC and Clang explicitly for the compiler
comparison.

```sh
lake build qoi-bench qoi-bench-fast qoi-bench-indexed qoi-bench-staged
gcc -O3 -std=c99 -Wall -Wextra bench/reference_driver.c -o .lake/build/bin/qoi-bench-c
clang -O3 -std=c99 -Wall -Wextra bench/reference_driver.c -o .lake/build/bin/qoi-bench-c-clang

python3 bench/run.py \
  --indexed .lake/build/bin/qoi-bench-indexed \
  --staged .lake/build/bin/qoi-bench-staged \
  --reference-clang .lake/build/bin/qoi-bench-c-clang \
  --iterations 35 --repeats 3
```

The default comparison is baseline Lean, verified optimized Lean, and the
first C driver. A separately built fused probe can join this run with
`--fused PATH` if it follows the same driver interface. The fused binary
is external to the build and CI. GitHub Actions runs the in-repository
variants and adds a throughput table to its run summary. Timing values
vary by machine and serve as measurements. Byte mismatches fail the run.
[Runner](../bench/run.py) · [Workflow](../.github/workflows/ci.yml) · [C snapshot](../bench/reference/README.md)

### What is timed

- Four deterministic packed RGB or RGBA fixtures at 1024 × 768 by default.
  Flat RGB stresses RUN, gradient RGB mixes RUN and small deltas, palette
  RGBA has repeated colors and varying alpha, and seeded noise RGBA
  stresses literal emission. Use `--width` and `--height` for another size.
- Each process warms up once. The timed section runs the codec in memory
  and includes allocation and output-buffer management. Input reads,
  fixture generation, output file writes, and byte comparisons sit
  outside the timed section. The Lean driver re-reads its input through
  an IO reference each iteration so the compiler cannot hoist encoding
  out of the loop.
- `--repeats` rotates the executable order across processes and reports
  median elapsed times. Throughput is decimal MB/s of uncompressed
  pixels, computed as `raw bytes × iterations × 1000 / nanoseconds`.
  Pin to one available core with `taskset -c CPU` for comparisons on
  shared Linux machines. Hosted CI runs are additional samples.
- The runner checks encoded byte identity against the C driver, and
  checks each decoded file against the original packed pixels. The
  drivers also check decoded metadata.
  [Lean driver](../Bench/Driver.lean) · [C driver](../bench/reference_driver.c)

## Current repository comparison

This local run used one pinned x86-64 core, 1024 × 768 fixtures, and
three rotated processes of 35 timed iterations. The C builds used GCC
14.2.0 and Clang 19.1.2. Values are encoding MB/s.

| Fixture | QOI bytes | Baseline Lean | Optimized Lean | Indexed Lean (exp.) | Staged Lean (exp.) | C reference (GCC) | C reference (Clang) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| flat RGB | 12,707 | 245.9 | 2183.1 | 1790.3 | 1517.2 | 2853.4 | 993.1 |
| gradient RGB | 526,866 | 181.6 | 789.2 | 967.1 | 871.8 | 1414.1 | 861.7 |
| palette RGBA | 243,468 | 318.2 | 1996.5 | 1888.7 | 1760.8 | 4027.7 | 1359.0 |
| noise RGBA | 3,929,220 | 113.3 | 249.9 | 688.7 | 787.2 | 1424.5 | 1010.1 |

For this build, both experimental encoders improved noise RGBA over Fast
and ran slower on flat RGB. The staged encoder was the fastest Lean
variant on noise in this run. The historical scratch results below
preserve the measurements from their original source and build layouts.

## Released codecs

The original verified baseline from `e72428e` lives in
[`QOI/Baseline/Codec.lean`](../QOI/Baseline/Codec.lean).
`import QOI` still provides its public entry points and theorem.

The initial baseline-only local run at 1024 × 768 used seven timed
iterations. C throughput was approximately 6–13× higher across the four
fixtures. The later optimized-codec run below used one pinned x86-64 core
and 35 timed iterations. Compare values within that run.

| Fixture | Encode baseline | Encode Fast | Encode C | Decode baseline | Decode Fast | Decode C |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Flat RGB | 283.9 | 2326.9 | 2427.8 | 313.8 | 3760.1 | 4716.8 |
| Gradient RGB | 214.4 | 878.0 | 1499.1 | 209.0 | 854.3 | 1468.9 |
| Palette RGBA | 329.3 | 1927.4 | 4311.0 | 287.9 | 1935.8 | 2631.3 |
| Noise RGBA | 117.7 | 281.2 | 1343.1 | 162.0 | 1067.3 | 1311.8 |

Values are MB/s. Fast reached 2.39–8.20× the baseline encoding throughput
and 4.09–11.98× the baseline decoding throughput. The largest remaining
encoding gap was noise RGBA. A separate local check decoded the eight
official QOI test images with the C reference, then compared re-encoding
and decoding their raw pixels across implementations. Median speedups
over baseline were 3.43× encode and 5.59× decode. The image corpus and
mutation checks were local validation runs. The synthetic fixtures are
the repeatable benchmark in CI. [Baseline PR](https://github.com/vkuncak/qoi-lean/pull/1) · [Optimized PR](https://github.com/vkuncak/qoi-lean/pull/2) · [Official images](https://qoiformat.org/)

### What changed in the generated code

Baseline pixel records lower to allocated Lean constructor objects.
Cursor updates call `lean_nat_add` and `lean_nat_sub`, and checked input
reads and pushes occur inside the loops. Fast uses packed `UInt32`
pixels, `USize` cursors, and a `Vector UInt32 64` cache. Its bounds
proofs let generated code call core `uget` and `uset` directly. The
packed hash and separate literal writer keep common RUN and INDEX
paths small. The decoder writes into an exact-size byte array.
It falls back to the baseline when the compressed body is too short to
contain the advertised pixels, using the QOI limit of 62 pixels per
body byte.

This follows lean-zip's use of packed data and presized output with a
verified cursor. After a native build, inspect the generated baseline
C under `.lake/build/ir/QOI/Baseline/` and the packed loops under
`.lake/build/ir/QOI/Fast/`. Search for `lean_alloc_ctor`,
`lean_nat_add`, `lean_byte_array_push`, and `lean_byte_array_uset`
inside the loop bodies. [Lean array primitives](https://github.com/leanprover/lean4/blob/v4.27.0/src/Init/Data/ByteArray/Basic.lean#L43-L102) · [lean-zip packed loops](https://github.com/kim-em/lean-zip/blob/2f7a63f38195bc667a926881b55d10c9f8a88eeb/Zip/Native/Deflate.lean#L2265) · [lean-zip indexed decode](https://github.com/kim-em/lean-zip/blob/2f7a63f38195bc667a926881b55d10c9f8a88eeb/Zip/Native/InflateFast.lean#L788)

In an earlier isolated decode experiment, the same packed parser wrote
with either pushes or indexed stores. At 1024 × 768, on a pinned core
with three rotated repetitions of 20 timed iterations, indexing improved
throughput from 252 to 3,393 MB/s on flat RGB, 309 to 777 on gradient RGB,
346 to 1,623 on palette RGBA, and 339 to 945 on noise RGBA. At
2048 × 1536 the ratio ranged from 2.53× to 8.43×. These measurements
isolated the writer choice before the final Fast decoder was integrated.
They are distinct from the released comparison above.

## Experimental pure Lean encoders

QOI's headers and maximum chunk width bound the encoder's output, but
the final encoded size is unknown until the last chunk. Fixed indexed
output starts with a conservatively sized zeroed buffer, writes bytes
at a cursor, and extracts the used prefix. The staged encoder fills a
reusable 4 KiB page with indexed writes and flushes it in bulk before
there is too little room for the next emission. Staging avoids
initializing or copying the entire worst-case output for highly
compressible input, at the cost of tracking the page cursor and
performing bulk copies.

These were measured in an earlier scratch run at 2048 × 1536, pinned
to one core, with the median of three process runs of nine timed iterations.
All encoded and decoded bytes matched. Values are encoding MB/s.

| Fixture | Verified Fast | Pure indexed | Pure staged | C |
| --- | ---: | ---: | ---: | ---: |
| Flat RGB | 2285 | 1415 | 2222 | 2822 |
| Gradient RGB | 810 | 1082 | 1058 | 1450 |
| Palette RGBA | 1903 | 2104 | 2260 | 4082 |
| Noise RGBA | 264 | 746 | 744 | 1386 |

The two variants substantially improved literal-heavy noise. Staging
kept flat RGB close to verified Fast and was the stronger tradeoff
across these fixtures. The benchmark commands above rebuild both variants
so a fresh run can measure the current code and toolchain.
[Indexed encoder](../QOI/Experiments/Indexed.lean) · [Staged encoder](../QOI/Experiments/Staged.lean)

## Generated-C experiments

These isolated native probes used byte-for-byte checks. They were
measured on scratch binaries. Their timings diagnose costs in the Lean
generated code and are separate from the in-repository codec results.

### Grouping writes

Of 786,432 pixels in the 1024 × 768 noise fixture, 783,478 emit the
five-byte RGBA chunk. The palette fixture emits that chunk only four
times. A fused native append checks ownership and capacity once, writes
the tag and pixel, and advances the buffer size once. Its fallback uses
five core byte pushes. In a standalone generated-C A/B, changing only
that append path raised noise encoding from 277 to 854 MB/s against
1,447 MB/s for C. The change removed about 84% of the elapsed-time gap
between the Fast encoder and C in that run.

A later 1024 × 768 comparison included the pure staged prototype and
used three rotated samples of 35 timed iterations. Values are encoding
MB/s.

| Fixture | Verified Fast | Pure staged | Fused probe | C |
| --- | ---: | ---: | ---: | ---: |
| Flat RGB | 2336.6 | 2223.8 | 2430.1 | 2752.0 |
| Noise RGBA | 272.7 | 791.3 | 808.8 | 1444.4 |

The fused probe's noise throughput was within about 2.2% of staged
Lean on this run. The flat fixture mostly uses RUN, so its measurement
does not isolate RGBA append work.

### Inlining, a scalar cursor, and a stack cache

Inlining the five-byte write eliminates the call to the literal writer
on this branch. A further probe holds the output cursor in a scalar
instead of updating the byte array's logical size after every literal.
It enters only with exclusive storage and enough capacity for the
remaining output, then commits the logical size before ordinary array
operations and on exit. The last probe also substitutes a 64-entry C
stack cache, removing generic array and reference-counting operations
from the hot path.

These pinned-core noise measurements give milliseconds per encode.
The reruns report medians of five rotated process runs of 45 timed
iterations. The C drivers used the same source with GCC 14.2 and
Clang 19 in these local probes.

| Run and size | Fused call | Inline with per-chunk checks | Inline with scalar cursor | Cursor and stack cache | C with GCC | C with Clang |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original stack-cache experiment, 1024 × 768 | 3.896 | — | 2.997 | 2.344 | 2.158 | 2.979 |
| Inlining rerun, 1024 × 768 | 3.886 | 3.348 | 2.966 | — | 2.278 | 3.073 |
| Inlining rerun, 2048 × 1536 | 17.212 | 14.333 | 13.077 | — | 8.871 | 12.274 |
| Stack-cache rerun, 1024 × 768 | 4.055 | — | 2.989 | 2.395 | 2.214 | 3.089 |

The original cursor-plus-stack probe removed about 89% of the
elapsed-time gap from the fused call to GCC. A separate cache-only
probe kept the fused writer and changed just the cache, moving noise
encoding from 803 to 993 MB/s. That is a different starting point from
the combined experiment. The individual gains overlap, so adding
them would overstate the improvement. GCC and Clang also produced
substantially different throughput with the same C source. In the
local disassembly, GCC generated a dedicated RGBA loop with a
single word load. Clang kept a per-pixel channel check and stored
the output position on the stack. Compare within each run and keep the toolchain visible when interpreting
near-parity with a particular C build.

### One wide RGBA input load

On noise RGBA at 1024 × 768, eight alternating pairs of 25 iterations
gave a median of 777.85 MB/s for the fused probe and 798.14 MB/s for
the same probe with a single 32-bit input load, a 2.6% gain with
overlapping sample ranges. The native disassembly shows one load
in the modified loop in place of four loads and packing. A separate
pure Lean byte recombination helper also compiled to one load with
Clang. The result leaves output and cache handling as higher-impact
work on this workload. [lean-zip word loads and stores](https://github.com/kim-em/lean-zip/blob/2f7a63f38195bc667a926881b55d10c9f8a88eeb/Zip/Native/Wide.lean#L8-L43)

## Proof scope and remaining work

- `QOI.decode_encode` proves a round trip for the baseline under the
  Bolts dimension, channel, and pixel-length constraints.
  `QOI.Fast.encode_eq` and `QOI.Fast.decode_eq` prove equality with
  the corresponding baseline functions, yielding
  `QOI.Fast.decode_encode` for the optimized public API. The test
  suite checks its axiom dependencies.
- The indexed and staged experiments use pure Lean and kernel-checked
  buffer invariants and prefix lemmas. Their end-to-end codec equality
  is outside those buffer theorems. Their current evidence of codec
  agreement is byte comparison in the benchmark. The C-surgery and
  fused probes are native diagnostics with a separate trust boundary.
- Lean bounds proofs and prefix lemmas establish which bytes may be
  read or written and the resulting byte sequence. The runtime chooses
  whether to mutate an exclusive array in place or take a copy.
  Reserving capacity leaves the logical size at zero, so indexed output
  first establishes the exact buffer size. Core `copySlice` copies a
  bounded span in bulk. A custom `@[extern]` implementation needs
  separate evidence that native code matches its Lean body, including
  shared buffers and exhausted capacity. The Lean axiom audit checks
  the proof over the Lean model. The pinned toolchain and byte checks
  also exercise the compiled behavior after toolchain changes.
  [Core allocation](https://github.com/leanprover/lean4/blob/v4.27.0/src/Init/Prelude.lean#L3342-L3385) · [Core slice implementation](https://github.com/leanprover/lean4/blob/v4.27.0/src/runtime/object.cpp#L2502-L2519) · [lean-zip extern models](https://github.com/kim-em/lean-zip/blob/2f7a63f38195bc667a926881b55d10c9f8a88eeb/Zip/Native/Wide.lean#L48-L94)

A proof bridge for staged encoding could compare the committed output
concatenated with the used page prefix to the ordinary append output
at every encoder step. It would need to preserve the same pixel-cache,
run-length, header, and trailer invariants when the page flushes. Larger
pages reduce bulk-copy calls and increase scratch space. Keeping cache
entries in unboxed native storage could reduce runtime overhead on
color-cache misses, but a native representation change needs either
compiler support or an explicit agreement obligation. A wide load or
append should be measured in isolation before becoming a dependency of
the verified path.
