import Proofs.CopyRISCV64Pointers

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchWord patchByte)

theorem Frame.transferWord {p : Placement} {base src dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base 28))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (srcInput : ∃ r ∈ inputs, Span r src 8) (dstOutput : Span output dst 8)
    (srcAligned : src.toNat % 8 = 0) (dstAligned : dst.toNat % 8 = 0) :
    ∃ u, Run base [28, 29] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 30) ∧
      u.mem = (Libp2p.VarintPut.RISCV64.patchWord t (p.physical dst) (extend_value false (mappedBytes (p.view t) src 8))).mem ∧
      (∀ q : GPR, q ≠ .value → q.get u = q.get t) := by
  let a := wordLoaded (p.view t) base src t
  have frameA : Frame p output s a := frame.linear base 28 .value _
  have pcA : a.regs.get? .PC = some (sitePC base 29) := by
    unfold a wordLoaded linearState
    rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  have read := frame.readPayload boundary (i := 28) (Or.inr rfl) srcInput (fun _ => srcAligned)
  have stagedFrame := frameA.staged base 29
  have write := boundary.write _ stagedFrame.stable dst dstOutput dstAligned
  have storeCode : CodeAt (p.view t) base 29 a := frameA.fetchCode boundary code pcA
  obtain ⟨u, eq, run, next, mem, regs⟩ :=
    wordTransfer source destination (frame.fetchCode boundary code pc) read storeCode write dstAligned
  refine ⟨u, run, ?_, next, mem, regs⟩
  rw [eq]
  exact (stagedFrame.patchWord boundary dst _ dstOutput).put .PC _ rfl

theorem Frame.transferByte {p : Placement} {base src dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base 35))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (srcInput : ∃ r ∈ inputs, Span r src 1) (dstOutput : output.Contains dst) :
    ∃ u, Run base [35, 36] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 37) ∧
      u.mem = (patchByte t (p.physical dst) ((extend_value true (mappedBytes (p.view t) src 1)).truncate 8)).mem ∧
      (∀ q : GPR, q ≠ .value → q.get u = q.get t) := by
  let a := byteLoaded (p.view t) base src t
  have frameA : Frame p output s a := frame.linear base 35 .value _
  have pcA : a.regs.get? .PC = some (sitePC base 36) := by
    unfold a byteLoaded linearState
    rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  have read := frame.readPayload boundary (i := 35) (Or.inl rfl) srcInput (fun h => False.elim ((by decide : (1 : Nat) ≠ 8) h))
  have stagedFrame := frameA.staged base 36
  have write := boundary.writeByte _ stagedFrame.stable dst dstOutput
  have storeCode : CodeAt (p.view t) base 36 a := frameA.fetchCode boundary code pcA
  obtain ⟨u, eq, run, next, mem, regs⟩ :=
    byteTransfer source destination (frame.fetchCode boundary code pc) read storeCode write
  refine ⟨u, run, ?_, next, mem, regs⟩
  rw [eq]
  exact (stagedFrame.patch dst _ dstOutput (boundary.ordinaryOutput dst dstOutput)).put .PC _ rfl

end Libp2p.Copy.RISCV64
