import QOI

namespace QOIBenchmark

open QOI

private def number (name input : String) : IO Nat := do
  match input.toNat? with
  | some value => pure value
  | none => throw (IO.userError s!"Invalid {name}: {input}")

private def requireSome (message : String) (result : Option α) : IO α :=
  match result with
  | some value => pure value
  | none => throw (IO.userError message)

def run (program : String) (encode : Image → Option ByteArray)
    (decode : ByteArray → Option Image) (args : List String) : IO Unit := do
  let [rawPath, width, height, channels, iterations, encodedPath, decodedPath] := args
    | throw (IO.userError s!"Usage: {program} raw width height channels iterations encoded decoded")
  let header : Header := ⟨← number "width" width, ← number "height" height,
    ← number "channels" channels⟩
  let iterations ← number "iterations" iterations
  if iterations = 0 then
    throw (IO.userError "At least one iteration is required")
  let image : Image := ⟨header, ← IO.FS.readBinFile rawPath⟩
  let encoded ← requireSome "encode failed" (encode image)
  let decoded ← requireSome "decode failed" (decode encoded)
  if decoded.header != header then
    throw (IO.userError "Decoded metadata differs from the input")

  -- Read the input through IO so the compiler cannot lift pure encoding
  -- out of the timed loop.
  let input ← IO.mkRef image
  let mut encodeNanos := 0
  let mut decodeNanos := 0
  for _ in [0:iterations] do
    let image ← input.get
    let start ← IO.monoNanosNow
    let encoded ← requireSome "encode failed" (encode image)
    let middle ← IO.monoNanosNow
    let decoded ← requireSome "decode failed" (decode encoded)
    let stop ← IO.monoNanosNow
    encodeNanos := encodeNanos + (middle - start)
    decodeNanos := decodeNanos + (stop - middle)
    if decoded.pixels.size != image.pixels.size then
      throw (IO.userError "Decoded size differs from the input")

  IO.FS.writeBinFile encodedPath encoded
  IO.FS.writeBinFile decodedPath decoded.pixels
  IO.println s!"{encodeNanos} {decodeNanos}"

end QOIBenchmark
