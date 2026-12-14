import Proofs.MsIsARM64Descriptor

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open ByteEquality.ARM64 (Event)
open MplexHeader (Span Disjoint)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (read64_after_write64)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem savedPrefix {base : Address} {s : State} (e : Entry base s) :
    (written s 3).read64 (stackWord s 2) = s.readReg64 .x29 ∧
    (written s 3).read64 (stackWord s 3) = s.readReg64 .lr := by
  let a := s.mem.write64 (stackWord s 2) (s.readReg64 .x29)
  let b := a.write64 (stackWord s 3) (s.readReg64 .lr)
  have low : Agree (written s 3) b (stackWord s 2) 8 :=
    Agree.write64 (fun _ _ => rfl) (stackWordSeparate e 2)
  have high : Agree (written s 3) b (stackWord s 3) 8 :=
    Agree.write64 (fun _ _ => rfl) (stackWordSeparate e 3)
  have first : Agree b a (stackWord s 2) 8 :=
    Agree.write64 (fun _ _ => rfl) (distinctWords s 2 3 (by decide))
  exact ⟨low.read64.trans (first.read64.trans (read64_after_write64 _ _ _)),
    high.read64.trans (read64_after_write64 _ _ _)⟩

theorem restorePath {base : Address} {s v : State} (e : Entry base s)
    (img : ImageLoaded base v.mem) (live : v.status = .Running)
    (pc : v.pc = resume base) (sp : v.sp = frameEnd s)
    (r0 : v.mem.canRead (stackWord s 2) 8 = true)
    (r1 : v.mem.canRead (stackWord s 3) 8 = true)
    (w0 : v.mem.read64 (stackWord s 2) = s.readReg64 .x29)
    (w1 : v.mem.read64 (stackWord s 3) = s.readReg64 .lr) :
    ∃ t, LocalRun base v (([17, 18, 19] : List Site).map (wrapperObserve base s)) t ∧
      t.pc = s.readReg64 .lr ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.mem = v.mem ∧ t.readReg64 .x0 = 0 := by
  have pos0 : stackWord s 2 = frameEnd s := (stackAt s 2 (by decide)).trans (BitVec.add_zero _)
  have pos1 : stackWord s 3 = frameEnd s + 8#64 := stackAt s 3 (by decide)
  have aligned : v.spAligned = true :=
    (MplexHeader.ARM64.sp_alignment v).mpr (sp.symm ▸ frameAligned e)
  let a := (v.writeReg64 .x0 0).setPC (pcAt base 18)
  let b := (((a.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
    (s.readReg64 .lr)).setPC (pcAt base 19)
  let t := b.setPC (s.readReg64 .lr)
  have one : LocalStep base v a (wrapperObserve base s 17) := by
    have pos : v.pc = pcAt base 17 := pc
    refine wrapperStep 17 img live pos ⟨(fun _ h => nomatch h), trivial⟩ ?_ ?_
    · change (v.writeReg64 .x0 0).advancePC = a
      change (v.writeReg64 .x0 0).setPC (v.pc + 4#64) = a
      rw [pc]
      exact congrArg (v.writeReg64 .x0 0).setPC (by
        change base + 68#64 + 4#64 = base + 72#64
        rw [BitVec.add_assoc]; rfl)
    · change (v.pc, []) = (pcAt base 17, [])
      rw [pos]
  have asp : a.sp = frameEnd s := sp
  have read0 : a.mem.canRead a.sp 8 = true := by
    change v.mem.canRead a.sp 8 = true
    rw [asp, ← pos0]
    exact r0
  have read1 : a.mem.canRead (a.sp + 8#64) 8 = true := by
    change v.mem.canRead (a.sp + 8#64) 8 = true
    rw [asp, ← pos1]
    exact r1
  have two : LocalStep base a b (wrapperObserve base s 18) := by
    have trace : observed a instructions[18]! = wrapperObserve base s 18 := by
      change (pcAt base 18, ([⟨a.sp, 8, false⟩, ⟨a.sp + 8#64, 8, false⟩] : List ByteEquality.ARM64.DataAccess)) = _
      rw [asp, ← pos1]
      rw [← pos0]
      rfl
    refine wrapperStep 18 img live rfl ?_ ?_ trace
    · refine ⟨?_, fun _ => aligned⟩
      intro access seen
      change access ∈ [⟨a.sp, 8, false⟩, ⟨a.sp + 8#64, 8, false⟩] at seen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · exact read0
      · exact read1
    · change (program base).evalInst instructions[18]! a = _
      rw [restore base a aligned read0 read1]
      have pop : a.sp + 64 = s.sp := by rw [asp]; exact BitVec.sub_add_cancel _ _
      have vf : a.mem.read64 a.sp = s.readReg64 .x29 := by rw [asp, ← pos0]; exact w0
      have vl : a.mem.read64 (a.sp + 8#64) = s.readReg64 .lr := by rw [asp, ← pos1]; exact w1
      rw [pop, vf, vl]
      change b.setPC (base + 72#64 + 4#64) = b
      rw [BitVec.add_assoc]
      rfl
  have last : LocalStep base b t (wrapperObserve base s 19) := by
    refine wrapperStep 19 img live rfl ⟨(fun _ h => nomatch h), trivial⟩ ?_ rfl
    change b.setPC (b.readReg64 .lr) = _
    have lr : b.readReg64 .lr = s.readReg64 .lr := by
      simp [b, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    rw [lr]
  refine ⟨t, .next one (.next two (.next last (.done _))), rfl, live, rfl, ?_, ?_, rfl, ?_⟩
  all_goals simp [t, b, a, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

end Libp2p.MsIs.ARM64
