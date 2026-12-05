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

The byte-for-byte round-trip theorem is in progress.
