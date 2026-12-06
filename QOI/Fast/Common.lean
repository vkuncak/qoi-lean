import QOI

namespace QOI.Fast

abbrev Pixel := UInt32

/-- Pack RGBA with red in the least significant byte. -/
@[inline] def pack (r g b a : UInt8) : Pixel :=
  r.toUInt32 + 256 * g.toUInt32 + 65536 * b.toUInt32 + 16777216 * a.toUInt32

namespace Pixel

@[inline] def r (p : Pixel) : UInt8 := p.toUInt8
@[inline] def g (p : Pixel) : UInt8 := (p >>> 8).toUInt8
@[inline] def b (p : Pixel) : UInt8 := (p >>> 16).toUInt8
@[inline] def a (p : Pixel) : UInt8 := (p >>> 24).toUInt8

private theorem channels_pack (red green blue alpha : UInt8) :
    (pack red green blue alpha).r = red ∧ (pack red green blue alpha).g = green ∧
    (pack red green blue alpha).b = blue ∧ (pack red green blue alpha).a = alpha := by
  simp only [r, g, b, a, pack, ← UInt8.toNat_inj, UInt32.toNat_toUInt8,
    UInt32.toNat_shiftRight, UInt32.toNat_mul, UInt32.toNat_add, UInt8.toNat_toUInt32,
    UInt32.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod]
  have hr := red.toNat_lt
  have hg := green.toNat_lt
  have hb := blue.toNat_lt
  have ha := alpha.toNat_lt
  omega

@[simp] theorem r_pack (r g b a : UInt8) : (pack r g b a).r = r :=
  (channels_pack r g b a).1

@[simp] theorem g_pack (r g b a : UInt8) : (pack r g b a).g = g :=
  (channels_pack r g b a).2.1

@[simp] theorem b_pack (r g b a : UInt8) : (pack r g b a).b = b :=
  (channels_pack r g b a).2.2.1

@[simp] theorem a_pack (r g b a : UInt8) : (pack r g b a).a = a :=
  (channels_pack r g b a).2.2.2

@[simp] theorem pack_channels (p : Pixel) : pack p.r p.g p.b p.a = p := by
  simp only [r, g, b, a, pack, ← UInt32.toNat_inj, UInt32.toNat_toUInt8,
    UInt32.toNat_shiftRight, UInt32.toNat_mul, UInt32.toNat_add, UInt8.toNat_toUInt32,
    UInt32.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod]
  have hp := p.toNat_lt
  omega

end Pixel

def toModel (p : Pixel) : QOI.Pixel := ⟨p.r, p.g, p.b, p.a⟩

def ofModel (p : QOI.Pixel) : Pixel := pack p.r p.g p.b p.a

@[simp] theorem toModel_pack (r g b a : UInt8) :
    toModel (pack r g b a) = ⟨r, g, b, a⟩ := by simp [toModel]

@[simp] theorem toModel_ofModel (p : QOI.Pixel) : toModel (ofModel p) = p := by
  cases p
  simp [ofModel]

@[simp] theorem ofModel_toModel (p : Pixel) : ofModel (toModel p) = p :=
  Pixel.pack_channels p

theorem toModel_injective : Function.Injective toModel :=
  Function.LeftInverse.injective ofModel_toModel

def initial : Pixel := pack 0 0 0 255

@[simp] theorem toModel_initial : toModel initial = QOI.initial := by simp [initial, QOI.initial]

@[inline] def Pixel.hash (p : Pixel) : UInt8 :=
  (p.r * 3 + p.g * 5 + p.b * 7 + p.a * 11) % 64

theorem Pixel.hash_lt (p : Pixel) : p.hash.toNat < 64 :=
  UInt8.toNat_mod_lt _ (by decide)

@[inline] def Pixel.slotU (p : Pixel) : USize := p.hash.toUSize

theorem Pixel.slotU_lt (p : Pixel) : p.slotU.toNat < 64 := by
  simpa [slotU] using p.hash_lt

@[simp] theorem slotU_toNat (p : Pixel) : p.slotU.toNat = (toModel p).slot := by
  exact UInt8.toNat_toUSize _

abbrev Cache := Vector UInt32 64

@[inline] def emptyCache : Cache := Vector.replicate 64 0

@[inline] def Cache.lookupU (cache : @& Cache) (i : USize) (hi : i.toNat < 64) : Pixel :=
  cache.uget i hi

@[inline] def Cache.storeU (cache : Cache) (i : USize) (p : Pixel) (hi : i.toNat < 64) : Cache :=
  ⟨cache.toArray.uset i p (by simpa using hi), by simp⟩

structure Cache.Agrees (fast : Cache) (slow : Array QOI.Pixel) : Prop where
  size : slow.size = 64
  slots : ∀ (i : Nat) (hi : i < 64),
    toModel (fast[i]'hi) = slow[i]?.getD default

theorem emptyCache_agrees : Cache.Agrees emptyCache QOI.emptyIndex := by
  refine ⟨by simp [QOI.emptyIndex], ?_⟩
  intro i hi
  have hs : i < QOI.emptyIndex.size := by simpa [QOI.emptyIndex]
  rw [Array.getElem?_eq_getElem hs]
  simp [emptyCache, QOI.emptyIndex]
  rfl

theorem lookupU_agrees {fast : Cache} {slow : Array QOI.Pixel} (h : fast.Agrees slow)
    (i : USize) (hi : i.toNat < 64) :
    toModel (fast.lookupU i hi) = slow[i.toNat]?.getD default :=
  h.slots i.toNat hi

theorem storeU_agrees {fast : Cache} {slow : Array QOI.Pixel} (h : fast.Agrees slow)
    (i : USize) (p : Pixel) (hi : i.toNat < 64) :
    (fast.storeU i p hi).Agrees (slow.set! i.toNat (toModel p)) := by
  refine ⟨by simpa using h.size, ?_⟩
  intro j hj
  change toModel ((fast.set i.toNat p hi)[j]'hj) =
    (slow.set! i.toNat (toModel p))[j]?.getD default
  by_cases hji : j = i.toNat
  · subst j
    have hs : i.toNat < slow.size := by rw [h.size]; exact hi
    simp [hs]
  · rw [Vector.getElem_set_ne hi hj (Ne.symm hji)]
    simpa [Ne.symm hji] using h.slots j hj

end QOI.Fast
