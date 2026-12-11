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
    ∃ u, RunAccess base [28, 29] [⟨src, 8, false⟩, ⟨dst, 8, true⟩] t u ∧ Frame p output s u ∧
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
    ∃ u, RunAccess base [35, 36] [⟨src, 1, false⟩, ⟨dst, 1, true⟩] t u ∧ Frame p output s u ∧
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

theorem Tail.successors {base : Address} {a b c d head : Index} {width delta : Word}
    (tail : Tail a b c d head width delta) :
    sequentialTarget base a = sitePC base b ∧ sequentialTarget base b = sitePC base c ∧
      sequentialTarget base c = sitePC base d := by
  cases tail <;> simp only [sequentialTarget, sitePC, BitVec.add_assoc] <;> exact ⟨rfl, rfl, rfl⟩

theorem Frame.iterationTail {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {a b c d head : Index}
    {width delta src dst remaining : Word}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (tail : Tail a b c d head width delta)
    (pc : t.regs.get? .PC = some (sitePC base a))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (count : GPR.count.get t = some remaining) :
    ∃ u, Run base [a, b, c, d] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base head) ∧
      GPR.source.get u = some (src + width) ∧ GPR.dest.get u = some (dst + width) ∧
      GPR.count.get u = some (remaining + delta) ∧ u.mem = t.mem ∧ GPR.scratch.get u = GPR.scratch.get t := by
  let x := linearState base a .source (src + width) t
  let y := linearState base b .dest (dst + width) x
  let z := linearState base c .count (remaining + delta) y
  have fx : Frame p output s x := frame.linear base a .source _
  have fy : Frame p output s y := fx.linear base b .dest _
  have fz : Frame p output s z := fy.linear base c .count _
  obtain ⟨ab, bc, cd⟩ := tail.successors (base := base)
  have xPC : x.regs.get? .PC = some (sitePC base b) := by
    unfold x linearState
    rw [read_put, ab]
  have yPC : y.regs.get? .PC = some (sitePC base c) := by
    unfold y linearState
    rw [read_put, bc]
  have zPC : z.regs.get? .PC = some (sitePC base d) := by
    unfold z linearState
    rw [read_put, cd]
  have last := boundary.profile _ (fz.staged base d).stable
  obtain ⟨u, eq, run, headPC, srcReg, dstReg, countReg, mem⟩ :=
    RISCV64.iterationTail tail source destination count (frame.fetchCode boundary code pc)
      (fx.fetchCode boundary code xPC) (fy.fetchCode boundary code yPC) (sitePC_even code.even head)
      ⟨fz.fetchCode boundary code zPC, last.1⟩
  refine ⟨u, run, ?_, headPC, srcReg, dstReg, countReg, mem, ?_⟩
  · rw [eq]
    exact fz.branch base d head
  · rw [eq]
    simp only [branchState_get, linearState_getOther (by decide : GPR.scratch ≠ GPR.count),
      linearState_getOther (by decide : GPR.scratch ≠ GPR.dest),
      linearState_getOther (by decide : GPR.scratch ≠ GPR.source)]

theorem Frame.iterationByte {p : Placement} {base src dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {count : Word}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 34))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (remaining : GPR.count.get t = some count) (nonempty : count ≠ 0)
    (srcInput : ∃ r ∈ inputs, Span r src 1) (dstOutput : output.Contains dst) :
    ∃ u, RunAccess base [34, 35, 36, 37, 38, 39, 40] [⟨src, 1, false⟩, ⟨dst, 1, true⟩] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 34) ∧
      u.mem = (patchByte t (p.physical dst) ((extend_value true (mappedBytes (p.view t) src 1)).truncate 8)).mem ∧
      GPR.source.get u = some (src + 1) ∧ GPR.dest.get u = some (dst + 1) ∧
      GPR.count.get u = some (count + (-1)) := by
  let a := fallthrough base 34 t
  obtain ⟨test, fa⟩ := frame.branchCompareZero boundary code pc
    (left := .count) Branch.byteDone remaining
  have testA : Fetched base 34 t a := by
    simpa only [testedState, decide_eq_false nonempty, Bool.false_eq_true, if_false] using test
  have frameA : Frame p output s a := by
    simpa only [testedState, decide_eq_false nonempty, Bool.false_eq_true, if_false] using fa
  have pcA : a.regs.get? .PC = some (sitePC base 35) := by
    unfold a fallthrough
    rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  have keep (q : GPR) : q.get a = q.get t := by
    simp only [a, fallthrough, GPR.getPC, RISCV64.staged, GPR.getNext]
  obtain ⟨b, transfer, frameB, pcB, write, regs⟩ := frameA.transferByte boundary code pcA
    ((keep _).trans source) ((keep _).trans destination) srcInput dstOutput
  have srcB := (regs .source (by decide)).trans ((keep _).trans source)
  have dstB := (regs .dest (by decide)).trans ((keep _).trans destination)
  have countB := (regs .count (by decide)).trans ((keep _).trans remaining)
  obtain ⟨u, tail, finalFrame, finalPC, finalSrc, finalDst, finalCount, sameMem, _⟩ :=
    frameB.iterationTail boundary code Tail.byte pcB srcB dstB countB
  have branchTrace := RunAccess.single testA (freeAccess_eq (show AccessFree 34 from trivial) t)
  have tailTrace := tail.accessFree (by
    intro i mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> trivial)
  have log := branchTrace.append (transfer.append tailTrace)
  exact ⟨u, log, finalFrame, finalPC, sameMem.trans write,
    finalSrc, finalDst, finalCount⟩

theorem Frame.iterationWord {p : Placement} {base src dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {count : Word}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 27))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (remaining : GPR.count.get t = some count) (threshold : GPR.scratch.get t = some (8 : Word)) (wordReady : ¬count.toNat < (8 : Word).toNat)
    (srcInput : ∃ r ∈ inputs, Span r src 8) (dstOutput : Span output dst 8)
    (srcAligned : src.toNat % 8 = 0) (dstAligned : dst.toNat % 8 = 0) :
    ∃ u, RunAccess base [27, 28, 29, 30, 31, 32, 33] [⟨src, 8, false⟩, ⟨dst, 8, true⟩] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 27) ∧
      u.mem = (Libp2p.VarintPut.RISCV64.patchWord t (p.physical dst) (extend_value false (mappedBytes (p.view t) src 8))).mem ∧
      GPR.source.get u = some (src + 8) ∧ GPR.dest.get u = some (dst + 8) ∧
      GPR.count.get u = some (count + (-8)) ∧ GPR.scratch.get u = some (8 : Word) := by
  let a := fallthrough base 27 t
  obtain ⟨test, fa⟩ := frame.branchCompare boundary code pc
    (left := .count) (right := .scratch) Branch.wordDone remaining threshold
  have testA : Fetched base 27 t a := by
    simpa only [testedState, decide_eq_false wordReady, Bool.false_eq_true, if_false] using test
  have frameA : Frame p output s a := by
    simpa only [testedState, decide_eq_false wordReady, Bool.false_eq_true, if_false] using fa
  have pcA : a.regs.get? .PC = some (sitePC base 28) := by
    unfold a fallthrough
    rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  have keep (q : GPR) : q.get a = q.get t := by
    simp only [a, fallthrough, GPR.getPC, RISCV64.staged, GPR.getNext]
  obtain ⟨b, transfer, frameB, pcB, write, regs⟩ := frameA.transferWord boundary code pcA
    ((keep _).trans source) ((keep _).trans destination) srcInput dstOutput srcAligned dstAligned
  have srcB := (regs .source (by decide)).trans ((keep _).trans source)
  have dstB := (regs .dest (by decide)).trans ((keep _).trans destination)
  have countB := (regs .count (by decide)).trans ((keep _).trans remaining)
  obtain ⟨u, tail, finalFrame, finalPC, finalSrc, finalDst, finalCount, sameMem, sameScratch⟩ :=
    frameB.iterationTail boundary code Tail.word pcB srcB dstB countB
  have branchTrace := RunAccess.single testA (freeAccess_eq (show AccessFree 27 from trivial) t)
  have tailTrace := tail.accessFree (by
    intro i mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> trivial)
  have log := branchTrace.append (transfer.append tailTrace)
  exact ⟨u, log, finalFrame, finalPC, sameMem.trans write,
    finalSrc, finalDst, finalCount,
    sameScratch.trans ((regs .scratch (by decide)).trans ((keep _).trans threshold))⟩

theorem Frame.startWord {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 26)) :
    ∃ u, Run base [26] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 27) ∧ u.mem = t.mem ∧ GPR.scratch.get u = some 8 ∧
      (∀ q : GPR, q ≠ .scratch → q.get u = q.get t) := by
  let u := linearState base 26 .scratch 8 t
  have ready : Fetched base 26 t u ∧ Frame p output s u :=
    frame.literal boundary code pc (dst := .scratch) Immediate.eight
  refine ⟨u, .single ready.1, ready.2, ?_, rfl, linearState_get, fun _ h => linearState_getOther h⟩
  unfold u linearState
  rw [read_put]
  simp only [sitePC, sequentialTarget, BitVec.add_assoc]
  rfl

theorem Frame.stopWord {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {count : Word}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 27))
    (remaining : GPR.count.get t = some count) (threshold : GPR.scratch.get t = some 8)
    (done : count.toNat < (8 : Word).toNat) :
    ∃ u, Run base [27] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 34) ∧ u.mem = t.mem ∧ (∀ q : GPR, q.get u = q.get t) := by
  obtain ⟨one, _⟩ := frame.branchCompare boundary code pc (left := .count) (right := .scratch)
    Branch.wordDone remaining threshold
  have taken : Fetched base 27 t (branchState base 27 34 t) := by
    simpa only [testedState, decide_eq_true done, if_true] using one
  exact ⟨_, .single taken, frame.branch base 27 34, read_put _ _ _, rfl, fun _ => branchState_get⟩

theorem Frame.stopByte {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 34))
    (remaining : GPR.count.get t = some 0) :
    ∃ u, Run base [34] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 41) ∧ u.mem = t.mem ∧ (∀ q : GPR, q.get u = q.get t) := by
  obtain ⟨one, _⟩ := frame.branchCompareZero boundary code pc (left := .count)
    Branch.byteDone remaining
  have taken : Fetched base 34 t (branchState base 34 41 t) := by
    simpa only [testedState, decide_true, if_true] using one
  exact ⟨_, .single taken, frame.branch base 34 41, read_put _ _ _, rfl, fun _ => branchState_get⟩

end Libp2p.Copy.RISCV64
