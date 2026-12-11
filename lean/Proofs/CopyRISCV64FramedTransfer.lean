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
    ∃ u, LocalAccess p base inputs output [28, 29] [⟨src, 8, false⟩, ⟨dst, 8, true⟩] t u ∧ Frame p output s u ∧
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
  have load := (frame.context boundary code).localLoad boundary pc (ptr := .source) (dst := .value)
    LoadSite.word source (show src + 0#64 = src from BitVec.add_zero _) srcInput (fun _ => srcAligned)
  have stagedFrame := frameA.staged base 29
  have readDst : GPR.dest.get a = some dst :=
    (linearState_getOther (by decide : GPR.dest ≠ GPR.value)).trans destination
  have store := (frameA.context boundary code).localWordStore boundary pcA readDst
    linearState_get dstOutput dstAligned
  have readTrace : accessAt t 28 = [⟨src, 8, false⟩] := by
    have access := loadAccess (ptr := .source) (dst := .value) LoadSite.word source
    change accessAt t 28 = [⟨src + 0#64, 8, false⟩] at access
    rw [BitVec.add_zero] at access
    exact access
  have trace := (LocalAccess.single load readTrace).append
    (LocalAccess.single store (wordStoreAccess readDst))
  refine ⟨_, trace, (stagedFrame.patchWord boundary dst _ dstOutput).put .PC _ rfl, ?_, rfl, ?_⟩
  · rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  · intro q apart
    rw [GPR.getPC]
    change q.get (RISCV64.put a .nextPC _) = _
    rw [GPR.getNext]
    exact linearState_getOther apart

theorem Frame.transferByte {p : Placement} {base src dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base 35))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (srcInput : ∃ r ∈ inputs, Span r src 1) (dstOutput : output.Contains dst) :
    ∃ u, LocalAccess p base inputs output [35, 36] [⟨src, 1, false⟩, ⟨dst, 1, true⟩] t u ∧ Frame p output s u ∧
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
  have load := (frame.context boundary code).localLoad boundary pc (ptr := .source) (dst := .value)
    LoadSite.byte source (show src + 0#64 = src from BitVec.add_zero _) srcInput (fun h => False.elim ((by decide : (1 : Nat) ≠ 8) h))
  have stagedFrame := frameA.staged base 36
  have readDst : GPR.dest.get a = some dst :=
    (linearState_getOther (by decide : GPR.dest ≠ GPR.value)).trans destination
  have store := (frameA.context boundary code).localByteStore boundary pcA readDst
    linearState_get dstOutput
  have readTrace : accessAt t 35 = [⟨src, 1, false⟩] := by
    have access := loadAccess (ptr := .source) (dst := .value) LoadSite.byte source
    change accessAt t 35 = [⟨src + 0#64, 1, false⟩] at access
    rw [BitVec.add_zero] at access
    exact access
  have trace := (LocalAccess.single load readTrace).append
    (LocalAccess.single store (byteStoreAccess readDst))
  refine ⟨_, trace, (stagedFrame.patch dst _ dstOutput (boundary.ordinaryOutput dst dstOutput)).put .PC _ rfl, ?_, rfl, ?_⟩
  · rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  · intro q apart
    rw [GPR.getPC]
    change q.get (RISCV64.put a .nextPC _) = _
    rw [GPR.getNext]
    exact linearState_getOther apart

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
    ∃ u, LocalRun p base inputs output [a, b, c, d] t u ∧ Frame p output s u ∧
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
  obtain ⟨opA, opB, opC, opD⟩ := tail.operations
  have readB : GPR.dest.get x = some dst :=
    (linearState_getOther (by decide : GPR.dest ≠ GPR.source)).trans destination
  have readC : GPR.count.get y = some remaining := by
    rw [linearState_getOther (by decide : GPR.count ≠ GPR.dest),
      linearState_getOther (by decide : GPR.count ≠ GPR.source)]
    exact count
  have one := (frame.context boundary code).localImmediate boundary pc opA source
  have two := (fx.context boundary code).localImmediate boundary xPC opB readB
  have three := (fy.context boundary code).localImmediate boundary yPC opC readC
  have four := (fz.context boundary code).localJump boundary zPC opD
  refine ⟨branchState base d head z, .step one (.step two (.step three (.single four))),
    fz.branch base d head, read_put _ _ _, ?_, ?_, ?_, rfl, ?_⟩
  · simp only [branchState_get, z, y, x,
      linearState_getOther (by decide : GPR.source ≠ GPR.count),
      linearState_getOther (by decide : GPR.source ≠ GPR.dest), linearState_get]
  · simp only [branchState_get, z, y,
      linearState_getOther (by decide : GPR.dest ≠ GPR.count), linearState_get]
  · simp only [branchState_get, z, linearState_get]
  · simp only [branchState_get, z, y, x, linearState_getOther (by decide : GPR.scratch ≠ GPR.count),
      linearState_getOther (by decide : GPR.scratch ≠ GPR.dest),
      linearState_getOther (by decide : GPR.scratch ≠ GPR.source)]

theorem Frame.iterationByte {p : Placement} {base src dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {count : Word}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 34))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (remaining : GPR.count.get t = some count) (nonempty : count ≠ 0)
    (srcInput : ∃ r ∈ inputs, Span r src 1) (dstOutput : output.Contains dst) :
    ∃ u, LocalAccess p base inputs output [34, 35, 36, 37, 38, 39, 40] [⟨src, 1, false⟩, ⟨dst, 1, true⟩] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 34) ∧
      u.mem = (patchByte t (p.physical dst) ((extend_value true (mappedBytes (p.view t) src 1)).truncate 8)).mem ∧
      GPR.source.get u = some (src + 1) ∧ GPR.dest.get u = some (dst + 1) ∧
      GPR.count.get u = some (count + (-1)) := by
  let a := fallthrough base 34 t
  obtain ⟨test, fa⟩ := frame.branchCompareZero boundary code pc
    (left := .count) Branch.byteDone remaining
  have testA : LocalAt p base inputs output 34 t a := by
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
  have branchTrace := LocalAccess.single testA (freeAccess_eq (show AccessFree 34 from trivial) t)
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
    ∃ u, LocalAccess p base inputs output [27, 28, 29, 30, 31, 32, 33] [⟨src, 8, false⟩, ⟨dst, 8, true⟩] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 27) ∧
      u.mem = (Libp2p.VarintPut.RISCV64.patchWord t (p.physical dst) (extend_value false (mappedBytes (p.view t) src 8))).mem ∧
      GPR.source.get u = some (src + 8) ∧ GPR.dest.get u = some (dst + 8) ∧
      GPR.count.get u = some (count + (-8)) ∧ GPR.scratch.get u = some (8 : Word) := by
  let a := fallthrough base 27 t
  obtain ⟨test, fa⟩ := frame.branchCompare boundary code pc
    (left := .count) (right := .scratch) Branch.wordDone remaining threshold
  have testA : LocalAt p base inputs output 27 t a := by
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
  have branchTrace := LocalAccess.single testA (freeAccess_eq (show AccessFree 27 from trivial) t)
  have tailTrace := tail.accessFree (by
    intro i mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> trivial)
  have log := branchTrace.append (transfer.append tailTrace)
  exact ⟨u, log, finalFrame, finalPC, sameMem.trans write,
    finalSrc, finalDst, finalCount,
    sameScratch.trans ((regs .scratch (by decide)).trans ((keep _).trans threshold))⟩

set_option maxHeartbeats 800000 in
theorem Frame.startWord {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 26)) :
    ∃ u, LocalRun p base inputs output [26] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 27) ∧ u.mem = t.mem ∧ GPR.scratch.get u = some 8 ∧
      (∀ q : GPR, q ≠ .scratch → q.get u = q.get t) := by
  let u := linearState base 26 .scratch 8 t
  have ready : LocalAt p base inputs output 26 t u ∧ Frame p output s u :=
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
    ∃ u, LocalRun p base inputs output [27] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 34) ∧ u.mem = t.mem ∧ (∀ q : GPR, q.get u = q.get t) := by
  obtain ⟨one, _⟩ := frame.branchCompare boundary code pc (left := .count) (right := .scratch)
    Branch.wordDone remaining threshold
  have taken : LocalAt p base inputs output 27 t (branchState base 27 34 t) := by
    simpa only [testedState, decide_eq_true done, if_true] using one
  exact ⟨_, .single taken, frame.branch base 27 34, read_put _ _ _, rfl, fun _ => branchState_get⟩

theorem Frame.stopByte {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 34))
    (remaining : GPR.count.get t = some 0) :
    ∃ u, LocalRun p base inputs output [34] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 41) ∧ u.mem = t.mem ∧ (∀ q : GPR, q.get u = q.get t) := by
  obtain ⟨one, _⟩ := frame.branchCompareZero boundary code pc (left := .count)
    Branch.byteDone remaining
  have taken : LocalAt p base inputs output 34 t (branchState base 34 41 t) := by
    simpa only [testedState, decide_true, if_true] using one
  exact ⟨_, .single taken, frame.branch base 34 41, read_put _ _ _, rfl, fun _ => branchState_get⟩

end Libp2p.Copy.RISCV64
