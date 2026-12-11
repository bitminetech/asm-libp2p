import Proofs.ByteComparisonARM64Call

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event)
open MplexHeader.ARM64.Memory (Agree)

def mismatchEvents (base : Address) (s : State) (valid : Bool) : List Event :=
  if valid then [(pcAt base 15, [⟨s.readReg64 .x3, 8, true⟩]), (pcAt base 16, []), (pcAt base 17, [])]
  else [(pcAt base 18, []), (pcAt base 19, [])]

private theorem result_fields (base : Address) (p : State) (valid : Bool) :
    let u := mismatchResult base p valid
    u.pc = continuation base ∧ u.sp = p.sp ∧ u.status = p.status ∧
      u.mem = (if valid then zeroOutput p else p.mem) ∧
      u.readReg64 .x0 = (if valid then 0 else 1) := by
  cases valid <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem unequal_invocation {base : Address} {s : State} (entry : Entry base s)
    (mismatch : leftLength s ≠ rightLength s) :
    ∃ t, Run base (frameEvents base s ++ lengthEvents base s ++ boundsEvents base (ready base s) ++
        mismatchEvents base s (outcome s).isSome ++ returnEvents base s) s t ∧
      t.pc = s.readReg64 .lr ∧ t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.mem = outputMemory s (outcome s) ∧ t.readReg64 .x0 = statusWord (outcome s) := by
  let a := ready base s
  let p := afterBounds base a
  have args0 : a.readReg64 .x0 = s.readReg64 .x0 :=
    ready_arg base s (by decide) (by decide) (by decide) (by decide)
  have args3 : p.readReg64 .x3 = s.readReg64 .x3 :=
    (bounds_arg base a .x3 (by decide) (by decide)).trans
      (ready_arg base s (by decide) (by decide) (by decide) (by decide))
  have aMem : a.mem = frameMemory s := ready_mem base s
  have pMem : p.mem = frameMemory s := (bounds_mem base a).trans aMem
  have aLive : a.status = .Running := (ready_live base s).trans entry.leaf.live
  have pLive : p.status = s.status := (bounds_live base a).trans (ready_live base s)
  have pSP : p.sp = frameBase s :=
    (bounds_arg base a .sp (by decide) (by decide)).trans (atLeaf_sp base s)
  have first := entry_to_ready entry
  have lens := compare_lengths entry
  have aPC : a.pc = pcAt base 5 := by
    simp [a, ready, afterLengths, State.setPC, lens.1, lens.2, mismatch]
  have image : ImageLoaded base (frameMemory s) :=
    Agree.comparisonImage (frame_preserves entry.frameApartImage) entry.image
  obtain ⟨r0, r1, r2, r3, _⟩ := entry.leaf.jobRead
  have bounds : Run base (boundsEvents base a) a p := by
    apply validate_both (aMem ▸ image) aPC aLive
    all_goals rw [aMem, args0]; apply frame_reads
    · exact r0
    · exact r1
    · exact r2
    · simpa only [BitVec.add_assoc] using r3
  have prediction := mismatch_reference entry mismatch
  have cert : ∃ u, Run base (mismatchEvents base s (outcome s).isSome) p u ∧
      u.pc = continuation base ∧ u.sp = frameBase s ∧ u.status = s.status ∧
      u.mem = outputMemory s (outcome s) ∧ u.readReg64 .x0 = statusWord (outcome s) := by
    by_cases valid : boundsValid a
    · rw [if_pos valid] at prediction
      have pc : p.pc = pcAt base 15 := (bounds_pc base a).trans (if_pos valid)
      have write : p.mem.canWrite (p.readReg64 .x3) 8 = true := by
        rw [pMem, args3]
        exact (frame_preserves entry.frameApartOutput).canWrite.trans entry.leaf.outputWrite
      have outMemory : zeroOutput p = outputMemory s (some false) := by
        rw [zeroOutput, pMem, args3]
        rfl
      have outImage : ImageLoaded base (zeroOutput p) := by
        rw [outMemory]
        exact Agree.comparisonImage (output_agree s (some false) entry.outputApartImage) image
      have run := accept_mismatch (pMem ▸ image) outImage pc (pLive.trans entry.leaf.live) write
      rw [args3] at run
      rw [prediction]
      obtain ⟨ret, sp, live, mem, st⟩ := result_fields base p true
      exact ⟨_, run, ret, sp.trans pSP, live.trans pLive, mem.trans outMemory, st⟩
    · rw [if_neg valid] at prediction
      have pc : p.pc = pcAt base 18 := (bounds_pc base a).trans (if_neg valid)
      have run := reject_mismatch (pMem ▸ image) pc (pLive.trans entry.leaf.live)
      rw [prediction]
      obtain ⟨ret, sp, live, mem, st⟩ := result_fields base p false
      exact ⟨_, run, ret, sp.trans pSP, live.trans pLive, mem.trans pMem, st⟩
  obtain ⟨u, result, pc, sp, live, mem, status⟩ := cert
  obtain ⟨last, ret, exitLive, exitSp, exitFP, exitLR, exitMem, exitStatus⟩ :=
    finish_call entry pc sp live mem
  exact ⟨returned u, ((first.trans bounds).trans result).trans last, ret, exitLive, exitSp,
    exitFP, exitLR, exitMem, exitStatus.trans status⟩

end Libp2p.ByteComparison.ARM64
