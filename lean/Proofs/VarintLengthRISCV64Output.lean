import Proofs.VarintLengthRISCV64Call

set_option linter.unusedSimpArgs false

namespace Libp2p.VarintLength.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Every byte of the physical output word is the corresponding little-endian byte. -/
theorem patchWord_byte (s : Machine) (physical value : Address) (i : Nat) (bound : i < 8) :
    (patchWord s physical value).mem[(physical + BitVec.ofNat 64 i).toNat]? =
      some ((value >>> (8 * i)).setWidth 8) := by
  have range : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [patchWord, range, List.foldl_cons, List.foldl_nil, patchByte, Std.ExtHashMap.getElem?_insert]
  all_goals simp only [beq_iff_eq, BitVec.toNat_inj, BitVec.add_right_inj, reduceCtorEq, if_false, if_true, Nat.reduceMul, BitVec.ushiftRight_zero]
  all_goals simp

/-- The caller sees every output byte through its virtual mapping. -/
theorem output_byte {p : Placement} {s u : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (inside : Span output out 8) (value : Address)
    (memory : u.mem = (patchWord s (p.physical out) value).mem)
    (i : Nat) (bound : i < 8) :
    (p.view u).byteAt (out + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  have byte := patchWord_byte s (p.physical out) value i bound
  rw [← boundary.contiguousOutput out inside i bound, ← memory] at byte
  change (u.mem[(p.physical (out + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [byte]
  rfl

end Libp2p.VarintLength.RISCV64
