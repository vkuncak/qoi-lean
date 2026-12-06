import QOI.Fast
import QOI.Experiments

open QOI

/-- info: 'QOI.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QOI.decode_encode

/-- info: 'QOI.Fast.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QOI.Fast.decode_encode

private def check (test : IO Bool) (label : String) : IO Unit := do
  unless ← test do
    throw (IO.userError label)

private def roundTrip (encode : Image → Option ByteArray) (decode : ByteArray → Option Image)
    (img : Image) : Bool :=
  match encode img >>= decode with
  | none => false
  | some output => output.header == img.header && output.pixels.data == img.pixels.data

private def randomPixels (count seed : Nat) : ByteArray := Id.run do
  let mut seed := seed.toUInt32
  let mut bytes := ByteArray.emptyWithCapacity count
  for _ in [0:count] do
    seed := seed * 1664525 + 1013904223
    bytes := bytes.push ((seed >>> 24).toUInt8)
  return bytes

private def checkCodec (codec : String) (encode : Image → Option ByteArray)
    (decode : ByteArray → Option Image) : IO Unit := do
  for channels in [3, 4] do
    for seed in [0:128] do
      let width := seed % 65 + 1
      let height := seed % 11 + 1
      let image : Image := ⟨⟨width, height, channels⟩,
        randomPixels (width * height * channels) seed⟩
      check (pure (roundTrip encode decode image))
        s!"{codec} round trip failed for {width}×{height}, {channels} channels"
  for width in [1, 15, 16, 17, 61, 62, 63, 124, 125] do
    let image : Image := ⟨⟨width, 1, 3⟩, ⟨Array.replicate (width * 3) 0⟩⟩
    let some bytes := encode image | throw (IO.userError "could not encode opaque black")
    check (pure (bytes.size = 22 + (width + 61) / 62 &&
      roundTrip encode decode image)) s!"{codec} run boundary failed for {width} pixels"
  let header : Array UInt8 := #[113, 111, 105, 102, 0, 0, 0, 3, 0, 0, 0, 1, 4, 0]
  let marker : Array UInt8 := #[0, 0, 0, 0, 0, 0, 0, 1]
  let fixture : ByteArray := ⟨header ++ #[0xc0, 0x7a, 0x35] ++ marker⟩
  let some decoded := decode fixture | throw (IO.userError "could not decode RUN/INDEX fixture")
  check (pure (decoded.pixels.data == #[0, 0, 0, 255, 1, 0, 0, 255, 0, 0, 0, 255]))
    "decoder must cache the initial pixel after RUN"
  check (pure (decode ⟨header ++ #[0xc0, 0xff, 1, 2, 3] ++ marker⟩).isNone)
    "decoder accepted an RGBA chunk truncated before the trailer"
  let hugeHeader : Header := ⟨8192, 8192, 4⟩
  let shortPayload : ByteArray := (headerList hugeHeader).toByteArray ++ ⟨#[253] ++ marker⟩
  check (pure (decode shortPayload).isNone) "decoder accepted a payload too short for its dimensions"

private def checkExperimentalEncoder (name : String) (encode : Image → Option ByteArray) :
    IO Unit := do
  for channels in [3, 4] do
    -- Long enough for literal-heavy output to cross multiple 4 KiB staging boundaries.
    let width := 4097
    let image : Image := ⟨⟨width, 1, channels⟩, randomPixels (width * channels) 42⟩
    let some expected := QOI.encode image | throw (IO.userError "baseline rejected staging fixture")
    let some actual := encode image | throw (IO.userError s!"{name} rejected staging fixture")
    check (pure (actual.data == expected.data)) s!"{name} changed the {channels}-channel codestream"
    check (pure (roundTrip encode QOI.Fast.decode image)) s!"{name} staging fixture round trip failed"
  let wrongLength : Image := ⟨⟨2, 1, 4⟩, ⟨#[0, 0, 0, 255]⟩⟩
  check (pure (encode wrongLength).isNone) s!"{name} accepted an incomplete pixel buffer"

def main : IO Unit := do
  checkCodec "Baseline" QOI.encode QOI.decode
  checkCodec "Optimized" QOI.Fast.encode QOI.Fast.decode
  checkExperimentalEncoder "Indexed" QOI.Experiments.encodeIndexed
  checkExperimentalEncoder "Staged" QOI.Experiments.encodeStaged
  IO.println "QOI tests passed"
