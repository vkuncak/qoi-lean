import QOI.Fast.Encode
import QOI.Fast.Decode

namespace QOI.Fast

/-- The optimized codec preserves the header and every pixel byte of a valid image. -/
theorem decode_encode (img : Image) (valid : img.Valid) :
    (encode img >>= decode) = some img := by
  rw [encode_eq, show decode = QOI.decode from funext decode_eq]
  exact QOI.decode_encode img valid

end QOI.Fast
