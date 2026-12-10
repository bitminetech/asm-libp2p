import Proofs.VarintLengthRISCV64Call

set_option linter.unusedSimpArgs false

namespace Libp2p.VarintLength.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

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

/-- Actual first-return execution exposes the reference length in caller memory. -/
theorem invoke_output {p : Placement} {s : Machine} {base input outputAddr target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (inputReg : s.regs.get? .x10 = some input) (outReg : s.regs.get? .x11 = some outputAddr)
    (linkReg : s.regs.get? .x1 = some target) (alignedInput : input.toNat % 8 = 0)
    (alignedOut : outputAddr.toNat % 8 = 0) (alignedLink : Sail.BitVec.access target 0 = 0#1)
    (loan : ∃ r ∈ inputs, Span r input 8) (inside : Span output outputAddr 8)
    (outside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ target) :
    ∃ u trace, FirstReturn base target s trace u ∧
      trace = callTrace base input outputAddr (mappedBytes (p.view s) input 8) ∧
      trace.length ≤ 43 ∧ Frame p output s u ∧
      u.regs.get? .x10 = some 0#64 ∧ u.regs.get? .PC = some target ∧
      ∀ i < 8, (p.view u).byteAt (outputAddr + BitVec.ofNat 64 i) =
        ((BitVec.ofNat 64 (reference (UInt64.ofBitVec (mappedBytes (p.view s) input 8)))) >>> (8 * i)).setWidth 8 := by
  obtain ⟨u, trace, run, traceEq, bound, frame, status, ret, memory⟩ :=
    invoke_first_return boundary valid loaded even pc inputReg outReg linkReg alignedInput alignedOut alignedLink loan inside outside
  refine ⟨u, trace, run, traceEq, bound, frame, status, ret, ?_⟩
  intro i hi
  exact output_byte boundary inside _ memory i hi

end Libp2p.VarintLength.RISCV64
