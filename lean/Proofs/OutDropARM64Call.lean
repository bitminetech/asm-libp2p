import Proofs.OutDropARM64Memory
import Proofs.CopyARM64Equal

namespace Libp2p.OutDrop.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open QEvent.ARM64 (x1 x2)

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem copyEntry {base : Addr} {s : State} (e : Entry base s) :
    Copy.ARM64.Entry (callee base) (calleeState base s) 0 capacity := by
  have notState {a : Addr} (inFrame : Span (frame s) 96 a) :
      ¬ Span (state s) (8+capacity) a := fun h => e.stateFrame a h inFrame
  have vectorSpan (a : Nat) (inside : Copy.Within (state s + 8#64).toNat capacity a) :
      Span (state s) (8+capacity) (BitVec.ofNat 64 a) := by
    obtain ⟨i, address⟩ := payloadByte e inside
    exact subspan (offset := 8) (by omega) ⟨i.val, i.isLt, address⟩
  have word2 : (slot s 2).toNat = s.sp.toNat - 96 + 16 := slot_nat e 2
  have word8 : (slot s 8).toNat = s.sp.toNat - 96 + 64 := slot_nat e 8
  have entryPayload : (state s + 8#64).toNat = (state s).toNat + 8 := payload_nat e
  have job := descriptor base s
  have dest : (calleeState base s).readReg64 .x2 = state s + 8#64 := rfl
  have source : (calleeState base s).readReg64 .x1 = slot s 8 := rfl
  have dict : (calleeState base s).readReg64 .x0 = slot s 2 := rfl
  refine {
    pc := ?_
    image := descImage e savedJob
    live := e.running
    descriptorAlignment := ?_
    descriptorFit := e.descriptorFits
    stackAlignment := stackAligned e
    layout := ?_
    distinct := ?_
    emptySeparate := ?_
    sourceMatch := ?_
    stateMatch := ?_
    descriptorRead := ?_
    buffers := ?_
    returnOutside := ?_ }
  · change callee base = Copy.ARM64.sitePC (callee base) 0
    simp [Copy.ARM64.sitePC]
  · rw [dict, word2]
    have aligned := stackAligned e
    rw [frame_nat s e.stackFits] at aligned
    omega
  · rw [job, source, dest, entryPayload]
    refine ⟨?_, ?_, ?_, ?_, .inr (.inr rfl)⟩
    · rw [word8]
      have aligned := stackAligned e
      rw [frame_nat s e.stackFits] at aligned
      omega
    · have := e.stateAlign
      omega
    · change (slot s 8).toNat + 0 < 2^64
      have := (slot s 8).isLt
      omega
    · change (state s).toNat + 8 + capacity < 2^64
      exact e.stateFits
  · rw [source, dest]
    intro eq
    exact notState (slotSpan s 8 (⟨0, by decide, by simp⟩ : Span (slot s 8) 8 (slot s 8)))
      (subspan (offset := 8) (by omega) (show Span (state s + 8#64) capacity (slot s 8) from
        ⟨0, by decide, by simpa using eq⟩))
  · intro _ h
    rw [source, dest] at h
    have p := vectorSpan _ h
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at p
    exact notState (slotSpan s 8 ⟨0, by decide, show slot s 8 = slot s 8 + 0#64 by simp⟩) p
  · rw [job]
    rfl
  · rw [job]
    rfl
  · unfold Copy.ARM64.readableDescriptor
    intro i
    have eq : slot s 2 + BitVec.ofNat 64 (8*i.val) = slot s (2+i.val) := by
      unfold slot
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [dict, eq]
    change (savedFrame s savedJob).canRead (slot s (2+i.val)) 8 = true
    apply savedRead
    exact e.stackRead ⟨2+i.val, by have := i.isLt; omega⟩
  · constructor
    · intro a h
      unfold Copy.Within at h
      omega
    · intro a h
      rw [dest] at h
      obtain ⟨i, eq⟩ := payloadByte e h
      change (savedFrame s savedJob).canRead (BitVec.ofNat 64 a) 1 = true
      apply savedRead
      rw [eq]
      exact (e.payloadRights i).1
    · intro a h
      rw [dest] at h
      obtain ⟨i, eq⟩ := payloadByte e h
      change (savedFrame s savedJob).canWrite (BitVec.ofNat 64 a) 1 = true
      rw [savedWrite, eq]
      exact (e.payloadRights i).2
    · intro a h
      rw [dest] at h
      intro i j k hk eq
      have kZero : k = 0 := by omega
      subst k
      have site : Span (callee base) 184 (Copy.ARM64.sitePC (callee base) i + BitVec.ofNat 64 j.val) := by
        refine ⟨4*i.val+j.val, by have := i.isLt; have := j.isLt; omega, ?_⟩
        simp [Copy.ARM64.sitePC, BitVec.ofNat_add, BitVec.add_assoc]
      rw [BitVec.add_zero] at eq
      exact e.stateCopy _ (vectorSpan a h) (eq ▸ site)
    · intro a h
      rw [dest] at h
      intro descriptorRange
      rw [dict] at descriptorRange
      have fit : (slot s 2).toNat + 48 < 2^64 := e.descriptorFits
      let i := a - (slot s 2).toNat
      have iv : i < 48 := by
        unfold Copy.Within at descriptorRange
        unfold i
        omega
      have address : BitVec.ofNat 64 a = slot s 2 + BitVec.ofNat 64 i := by
        have eq : a = (slot s 2).toNat + i := by
          unfold Copy.Within at descriptorRange
          unfold i
          omega
        rw [eq, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact notState (subspan (offset := 16) (by decide) (show Span (slot s 2) 48 _ from ⟨i, iv, address⟩))
        (vectorSpan a h)
  · intro i h
    have ret : Span base 104 (resume base) := ⟨76, by decide, rfl⟩
    have atCopy : Span (callee base) 184 (Copy.ARM64.sitePC (callee base) i) :=
      ⟨4*i.val, by have := i.isLt; omega, rfl⟩
    exact e.codeSeparate _ (h ▸ ret) atCopy

theorem job_exact {base : Addr} {s : State} (valid : accepts (length s) (count s)) :
    (Copy.ARM64.readJob (calleeState base s)).toJob = job (length s) (count s) := by
  rw [descriptor]
  have rest : (length s - count s) < 2^64 := by
    have bounded := valid.2
    unfold capacity at bounded
    omega
  change Copy.Job.mk 1 0 768 _ 0 ((BitVec.ofNat 64 (length s - count s)).toNat) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rest]
  rfl

theorem liftCopy {base : Addr} {s t : State} {events : List Event}
    (execution : Copy.ARM64.Observed (callee base) events s t) :
    Retires base events s t := by
  induction execution with
  | done u => exact .done u
  | step actual _ later => exact .next (.copy actual) later

theorem invoke {base : Addr} {s : State} (e : Entry base s)
    (valid : accepts (length s) (count s)) :
    ∃ t, Retires base (Copy.ARM64.callTrace (callee base) (calleeState base s))
        (calleeState base s) t ∧
      Copy.ARM64.Serial (callee base) (calleeState base s) t ∧
      Copy.ARM64.ABI (calleeState base s) t ∧ t.readReg64 .x0 = 0 ∧
      (∀ a, t.mem.perm a = (calleeState base s).mem.perm a) ∧
      Copy.ARM64.Shadow t.mem
        (Copy.runJob (Copy.ARM64.byteView (calleeState base s).mem)
          (job (length s) (count s)) (slot s 8).toNat (state s + 8#64).toNat).2 := by
  obtain ⟨t, serial, _, abi, result, _, perm, _⟩ :=
    Copy.ARM64.serialExecution (copyEntry e)
  have spec : Copy.ARM64.expected (calleeState base s) =
      Copy.runJob (Copy.ARM64.byteView (calleeState base s).mem)
        (job (length s) (count s)) (slot s 8).toNat (state s + 8#64).toNat := by
    unfold Copy.ARM64.expected
    rw [job_exact valid]
    rfl
  unfold Copy.ARM64.Result at result
  rw [spec] at result
  have ok := (copy_payload (source := (slot s 8).toNat)
    (state := (state s + 8#64).toNat) valid
    (Copy.ARM64.byteView (calleeState base s).mem)).1
  refine ⟨t, liftCopy serial, serial, abi, ?_, perm, result.2⟩
  rw [result.1, ok]
  rfl

private theorem copyStepCells {base : Addr} {s t : State}
    {i : Copy.ARM64.Site} (step : Copy.ARM64.StepAt (Copy.ARM64.program base) base i s t)
    (a : Addr) (safe : ∀ access ∈ Copy.ARM64.accessAt s i, access.write = true →
      ¬ Span access.address access.count a) : t.mem.cells a = s.mem.cells a := by
  cases step
  rename_i pc live fetch
  rw [← getElem!_pos Copy.ARM64.instructions i.val i.isLt]
  by_cases idx : i.val = 32
  · rw [idx]
    have apart := safe ⟨s.readReg64 .x2, 8, true⟩ (by change _ ∈ _; simp [Copy.ARM64.accessAt, idx, Copy.ARM64.instructions, MemWidth.bytes]) rfl
    by_cases grant : s.mem.canWrite (s.readReg64 .x2) 8 = true
    · rw [Copy.ARM64.storeWord base s grant]
      exact MplexHeader.ARM64.Memory.write64_outside _ _ _ _ apart
    · have deny : s.mem.canWrite (s.readReg64 .x2) 8 = false := by
        cases check : s.mem.canWrite (s.readReg64 .x2) 8 <;> simp_all
      simp [Copy.ARM64.instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned,
        evalAddrMode, AddrMode.baseReg, checkRegSPAligned, MemWidth.bytes, deny, State.setStatus]
  by_cases idx : i.val = 37
  · rw [idx]
    have apart := safe ⟨s.readReg64 .x2, 1, true⟩ (by change _ ∈ _; simp [Copy.ARM64.accessAt, idx, Copy.ARM64.instructions, MemWidth.bytes]) rfl
    by_cases grant : s.mem.canWrite (s.readReg64 .x2) 1 = true
    · rw [Copy.ARM64.storeByte base s grant]
      have neq : a ≠ s.readReg64 .x2 := by
        intro h
        exact apart ⟨0, by change 0 < 1; decide, h.trans (BitVec.add_zero _).symm⟩
      change (s.mem.write8 (s.readReg64 .x2) ((s.readReg64 .x4).truncate 8)).cells a = _
      simp [Memory.write8, neq]
    · have deny : s.mem.canWrite (s.readReg64 .x2) 1 = false := by
        cases check : s.mem.canWrite (s.readReg64 .x2) 1 <;> simp_all
      simp [Copy.ARM64.instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned,
        evalAddrMode, AddrMode.baseReg, checkRegSPAligned, MemWidth.bytes, deny, State.setStatus]
  have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 30 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 35 ∨ i.val = 36 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 39 ∨ i.val = 40 ∨ i.val = 41 ∨ i.val = 42 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 45 := by omega
  rcases indices with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]
  all_goals first
  | contradiction
  | rfl
  | simp [Copy.ARM64.instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned,
      evalAddrMode, AddrMode.baseReg, checkRegSPAligned, extendVal, MemWidth.bytes,
      State.setStatus, State.setPC, State.advancePC, State.writeReg, State.writeReg64] <;>
    repeat' split <;> rfl

theorem copyCells {base : Addr} {s t : State} {trace : List Event}
    (run : Copy.ARM64.Observed base trace s t) (a : Addr)
    (safe : ∀ event ∈ trace, ∀ access ∈ event.2, access.write = true →
      ¬ Span access.address access.count a) : t.mem.cells a = s.mem.cells a := by
  induction run with
  | done => rfl
  | step step _ ih =>
    exact (ih (fun event h => safe event (List.mem_cons_of_mem _ h))).trans
      (copyStepCells step a (safe _ (List.mem_cons_self)))

theorem copyBufferCells {base : Addr} {s t : State} (e : Entry base s)
    (run : Copy.ARM64.Serial (callee base) (calleeState base s) t) :
    ∀ a, ¬ Span (state s + 8#64) capacity a →
      t.mem.cells a = (calleeState base s).mem.cells a := by
  intro a outside
  apply copyCells run
  intro event seen access touched writes hit
  obtain ⟨i, inside, addr⟩ := hit
  have bounds := Copy.ARM64.callAccess (copyEntry e) seen touched i inside
  simp only [writes, if_true] at bounds
  have within : Copy.Within (state s + 8#64).toNat capacity (access.address.toNat+i) := bounds.2
  obtain ⟨j, address⟩ := payloadByte e within
  apply outside
  refine ⟨j.val, j.isLt, ?_⟩
  rw [addr, ← address, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Libp2p.OutDrop.ARM64
