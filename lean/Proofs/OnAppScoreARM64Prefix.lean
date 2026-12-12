import Proofs.OnAppScoreARM64Setup

namespace Libp2p.OnAppScore.ARM64

open Arm64
open Slot.ARM64 (x2 x3 x4 x5)
open MplexHeader (Span Disjoint subspan partition)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (write8_allPerm write8_perm)
open Handle.ARM64 (load store write)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

omit placement peerPlacement in
def spilled (s : State) : Memory :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s + 8) (s.readReg64 .lr)

omit peerPlacement in
theorem eval_enter (base : Val) (s : State) (align : s.spAligned = true)
    (w0 : s.mem.canWrite (frame s) 8 = true) (w1 : s.mem.canWrite (frame s + 8#64) 8 = true) :
    (program base).evalInst instructions[0]! s = {s with sp := frame s, mem := spilled s, pc := s.pc + 4} := by
  have addr : s.sp + 18446744073709551568#64 = frame s := by unfold frame; bv_omega
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, align, addr, w0, w1,
    Memory.writeSized, spilled, State.writeReg, State.writeReg64, State.setMem, State.advancePC]

omit peerPlacement in
theorem eval_save (base : Val) (t : State) (align : t.spAligned = true)
    (w0 : t.mem.canWrite (t.sp + 16#64) 8 = true)
    (w1 : t.mem.canWrite (t.sp + 16#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[2]! t =
      (t.setMem ((t.mem.write64 (t.sp + 16) (t.readReg64 .x0)).write64
        (t.sp + 16 + 8) (t.readReg64 .x1))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, align, w0, w1, Memory.writeSized]

omit peerPlacement in
theorem eval_result_pointer (base : Val) (t : State) :
    (program base).evalInst instructions[3]! t = write t x2 (t.sp + 32) := by
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, write, State.readReg,
    State.writeReg, evalAddSub, AddWithCarry64]
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.add_comm, State.readReg64]

omit peerPlacement in
theorem eval_open_frame (base : Val) (t : State) :
    (program base).evalInst instructions[1]! t = write t .x29 t.sp := by
  simp [instructions, write, Program.evalInst, execInstWithSvc, execAddSubImm,
    State.readReg, State.writeReg, evalAddSub, AddWithCarry64]
  rfl

private theorem fiveSteps (base : Val) (s0 s1 s2 s3 s4 s5 : State)
    (e0 e1 e2 e3 e4 : Access) (p0 : Step base s0 s1 e0) (p1 : Step base s1 s2 e1)
    (p2 : Step base s2 s3 e2) (p3 : Step base s3 s4 e3) (p4 : Step base s4 s5 e4) :
    Retires base [e0,e1,e2,e3,e4] s0 s5 :=
  .next p0 (.next p1 (.next p2 (.next p3 (.next p4 (.done s5)))))

omit peerPlacement in
def prefix1 (base : Val) (s : State) : State :=
  {s with sp := frame s, mem := spilled s, pc := site base 1}

omit peerPlacement in
def prefix2 (base : Val) (s : State) : State :=
  ((prefix1 base s).writeReg64 .x29 (frame s)).setPC (site base 2)

omit peerPlacement in
def prefix3 (base : Val) (s : State) : State :=
  {prefix2 base s with mem := before s, pc := site base 3}

omit peerPlacement in
def prefix4 (base : Val) (s : State) : State :=
  ((prefix3 base s).writeReg64 x2 (resultSlot s)).setPC (site base 4)

private theorem prefix_first {base s extent g} (e : Entry base s extent g) :
    Step base s (prefix1 base s) (site base 0, [(frame s, 8, true), (frame s + 8, 8, true)]) := by
  have w0 : s.mem.canWrite (frame s) 8 = true := by simpa using stack_write e 0
  have w1 : s.mem.canWrite (frame s + 8) 8 = true := stack_write e 1
  have alignment := MplexHeader.ARM64.sp_alignment s |>.mpr e.alignedStack
  have frameAddr : s.sp + 18446744073709551568#64 = frame s := by
    unfold frame
    bv_omega
  refine retireAt 0 e.loaded e.running (by simpa [site] using e.entryPC) ?_ ?_ ?_
  · refine ⟨?_, fun _ => alignment⟩
    intro a n w seen
    change (a,n,w) ∈ [(s.sp + 18446744073709551568#64, 8, true),
      (s.sp + 18446744073709551568#64 + 8, 8, true)] at seen
    rw [frameAddr] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
    rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact w0
    · exact w1
  · refine (eval_enter base s alignment w0 w1).trans ?_
    rw [e.entryPC]
    rfl
  · simp [instructions, Peer.ARM64.observed, evalAddrMode, State.readReg64, frameAddr,
      e.entryPC, setupTrace, site]

private theorem prefix_second {base s extent g} (e : Entry base s extent g) :
    Step base (prefix1 base s) (prefix2 base s) (site base 1, []) := by
  let s1 := prefix1 base s
  have preserve : HasImage base (spilled s) := by
    intro i
    obtain ⟨al, ex, bytes⟩ := e.loaded i
    have same : Agree (spilled s) s.mem base 56 := by
      unfold spilled
      apply Agree.write64 (Agree.write64 (fun _ _ => rfl) _)
      · exact fun a here word => e.imageStack a here (stack_member s (offset := 8) (size := 8) (by decide) word)
      · exact fun a here word => e.imageStack a here (stack_member s (offset := 0) (size := 8) (by decide) (by simpa using word))
    have here := same.subspan (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
    exact ⟨al, here.canExec.trans ex, here.read32.trans bytes⟩
  refine retireAt 1 preserve e.running rfl (by exact ⟨(fun _ _ _ h => nomatch h), True.intro⟩) ?_ rfl
  refine (eval_open_frame base s1).trans ?_
  exact congrArg ((s1.writeReg64 .x29 (frame s)).setPC) (nextSite base 1)

private theorem prefix_third {base s extent g} (e : Entry base s extent g) :
    Step base (prefix2 base s) (prefix3 base s) (site base 2, [(frame s + 16, 8, true), (frame s + 24, 8, true)]) := by
  let s2 := prefix2 base s
  have w2 : (spilled s).canWrite (frame s + 16) 8 = true := by
    simp only [spilled, Memory.canWrite, Memory.write64, write8_allPerm]
    exact stack_write e 2
  have w3 : (spilled s).canWrite (frame s + 24) 8 = true := by
    simp only [spilled, Memory.canWrite, Memory.write64, write8_allPerm]
    exact stack_write e 3
  have frameAlignment : s2.spAligned = true :=
    (MplexHeader.ARM64.sp_alignment s2).mpr (frame_aligned e)
  have preserve : HasImage base (spilled s) := by
    intro i
    obtain ⟨al, ex, bytes⟩ := e.loaded i
    have same : Agree (spilled s) s.mem base 56 := by
      unfold spilled
      apply Agree.write64 (Agree.write64 (fun _ _ => rfl) _)
      · exact fun a here word => e.imageStack a here (stack_member s (offset := 8) (size := 8) (by decide) word)
      · exact fun a here word => e.imageStack a here (stack_member s (offset := 0) (size := 8) (by decide) (by simpa using word))
    have here := same.subspan (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
    exact ⟨al, here.canExec.trans ex, here.read32.trans bytes⟩
  refine retireAt 2 preserve e.running rfl ?_ ?_ ?_
  · refine ⟨?_, fun _ => frameAlignment⟩
    intro a n w seen
    change (a,n,w) ∈ [(frame s + 16, 8, true), (frame s + 16 + 8, 8, true)] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      BitVec.add_assoc, show (16#64 + 8) = 24 from rfl] at seen
    rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact w2
    · exact w3
  · have sum : frame s + 16#64 + 8#64 = frame s + 24#64 := by rw [BitVec.add_assoc]; rfl
    have wa : s2.mem.canWrite (s2.sp + 16#64) 8 = true := w2
    have wb : s2.mem.canWrite (s2.sp + 16#64 + 8#64) 8 = true := by
      change (spilled s).canWrite (frame s + 16#64 + 8#64) 8 = true
      rw [sum]
      exact w3
    refine (eval_save base s2 frameAlignment wa wb).trans ?_
    let m := (spilled s).write64 (frame s + 16) (node s)
    change (s2.setMem (m.write64 (frame s + 16#64 + 8#64) (input s))).setPC
      (site base 2 + 4#64) = _
    rw [sum, nextSite]
    rfl
  · change (site base 2, [(frame s + 16, 8, true), (frame s + 16 + 8, 8, true)]) = _
    rw [BitVec.add_assoc]
    rfl

private theorem prefix_fourth {base s extent g} (e : Entry base s extent g) :
    Step base (prefix3 base s) (prefix4 base s) (site base 3, []) := by
  let s3 := prefix3 base s
  refine retireAt 3 (loaded_before e) e.running rfl (by exact ⟨(fun _ _ _ h => nomatch h), True.intro⟩) ?_ rfl
  refine (eval_result_pointer base s3).trans ?_
  exact congrArg ((s3.writeReg64 x2 (resultSlot s)).setPC) (nextSite base 3)

private theorem prefix_fifth {base s extent g} (e : Entry base s extent g) :
    Step base (prefix4 base s) (ready base s) (site base 4, []) := by
  let s4 := prefix4 base s
  refine retireAt 4 (loaded_before e) e.running rfl (by exact ⟨(fun _ _ _ h => nomatch h), True.intro⟩) ?_ rfl
  change (s4.writeReg64 .lr (site base 4 + 4#64)).setPC (site base 4 + callDelta) = _
  rw [call_target, nextSite]
  rfl

theorem setup_steps {base s extent g} (e : Entry base s extent g) :
    Retires base (setupTrace base s) s (ready base s) := by
  unfold setupTrace
  exact fiveSteps base s (prefix1 base s) (prefix2 base s) (prefix3 base s) (prefix4 base s)
    (ready base s) _ _ _ _ _ (prefix_first e) (prefix_second e) (prefix_third e)
    (prefix_fourth e) (prefix_fifth e)

end Libp2p.OnAppScore.ARM64
