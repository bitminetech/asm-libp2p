import Proofs.YamuxHeaderX86_64Invocation
import Proofs.YamuxHeaderReference

namespace Libp2p.YamuxHeader.X86_64
open X86

theorem bswap_low_byte (v : BitVec 64) :
    (Value.bswap .d v).setWidth 8 = v.extractLsb' 24 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem bswap_byte_8 (v : BitVec 64) :
    ((Value.bswap .d v) >>> 8).setWidth 8 = v.extractLsb' 16 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem bswap_byte_16 (v : BitVec 64) :
    ((Value.bswap .d v) >>> 16).setWidth 8 = v.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem bswap_byte_24 (v : BitVec 64) :
    ((Value.bswap .d v) >>> 24).setWidth 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem rotate_byte_0 (v : BitVec 64) (cf : Bool) :
    ((Value.writeView .w v (Flags.rotResult .rol .w (Value.trunc .w v) cf 8)) >>> 0).setWidth 8 = v.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Flags.rotResult, Value.trunc, Size.bits, Size.mask,
    hi]
theorem rotate_byte_8 (v : BitVec 64) (cf : Bool) :
    ((Value.writeView .w v (Flags.rotResult .rol .w (Value.trunc .w v) cf 8)) >>> 8).setWidth 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Flags.rotResult, Value.trunc, Size.bits, Size.mask,
    hi]
theorem actual_bswap_low_byte (v : BitVec 64) :
    (Value.trunc .d (Value.writeView .d v (Value.bswap .d (Value.trunc .d v)))).setWidth 8 = v.extractLsb' 24 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem actual_bswap_byte_8 (v : BitVec 64) :
    ((Value.trunc .d (Value.writeView .d v (Value.bswap .d (Value.trunc .d v)))) >>> 8).setWidth 8 = v.extractLsb' 16 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem actual_bswap_byte_16 (v : BitVec 64) :
    ((Value.trunc .d (Value.writeView .d v (Value.bswap .d (Value.trunc .d v)))) >>> 16).setWidth 8 = v.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem actual_bswap_byte_24 (v : BitVec 64) :
    ((Value.trunc .d (Value.writeView .d v (Value.bswap .d (Value.trunc .d v)))) >>> 24).setWidth 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Value.bswap, Value.byteRev, Value.trunc, List.range, List.range.loop, Size.bytes, Size.mask,
    hi]
theorem actual_rotate_byte_0 (v : BitVec 64) (cf : Bool) :
    ((Value.trunc .w (Value.writeView .w v (Flags.rotResult .rol .w (Value.trunc .w v) cf 8))) >>> 0).setWidth 8 = v.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Flags.rotResult, Value.trunc, Size.bits, Size.mask,
    hi]
theorem actual_rotate_byte_8 (v : BitVec 64) (cf : Bool) :
    ((Value.trunc .w (Value.writeView .w v (Flags.rotResult .rol .w (Value.trunc .w v) cf 8))) >>> 8).setWidth 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [Value.writeView, Flags.rotResult, Value.trunc, Size.bits, Size.mask,
    hi]

end Libp2p.YamuxHeader.X86_64
