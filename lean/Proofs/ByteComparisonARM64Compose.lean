import Proofs.ByteComparisonARM64Memory

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event x5 x7 x8 x9)
open Discv5.Baseline (Region)
open Libp2p.MplexHeader (Disjoint Span subspan)
open Libp2p.MplexHeader.ARM64.Memory (Agree)


def leafInput (base : Address) (s : State) : State :=
  (s.writeReg64 .lr (continuation base)).setPC (callee base)

structure Entry (base : Address) (s : State) : Prop where
  pc : s.pc = pcAt base 0
  image : ImageLoaded base s.mem
  leaf : Libp2p.ByteEquality.ARM64.Entry (callee base) (leafInput base s)
  outside : ∀ i : Site, s.readReg64 .lr ≠ pcAt base i
  outsideLeaf : ∀ i : Libp2p.ByteEquality.ARM64.Site, s.readReg64 .lr ≠ Libp2p.ByteEquality.ARM64.pcAt (callee base) i
  frameNonwrap : 16 ≤ s.sp.toNat
  descriptorFit : Region.Valid ⟨s.readReg64 .x0, 48⟩
  rightLengthRead : s.mem.canRead (s.readReg64 .x0 + 40#64) 8 = true
  frameReads : s.mem.canRead (frameBase s) 8 = true ∧
    s.mem.canRead (frameBase s + 8#64) 8 = true
  frameWrites : s.mem.canWrite (frameBase s) 8 = true ∧
    s.mem.canWrite (frameBase s + 8#64) 8 = true
  frameApartJob : Disjoint (s.readReg64 .x0) 48 (frameBase s) 16
  frameApartLeft : Disjoint (s.readReg64 .x1) (Libp2p.ByteEquality.ARM64.leftRegion s).size (frameBase s) 16
  frameApartRight : Disjoint (s.readReg64 .x2) (Libp2p.ByteEquality.ARM64.rightRegion s).size (frameBase s) 16
  frameApartOutput : Disjoint (s.readReg64 .x3) 8 (frameBase s) 16
  frameApartImage : Disjoint base 92 (frameBase s) 16
  frameApartLeaf : Disjoint (callee base) 144 (frameBase s) 16
  outputApartImage : Disjoint base 92 (s.readReg64 .x3) 8
  outputApartJob : Disjoint (s.readReg64 .x0) 48 (s.readReg64 .x3) 8

def ready (base : Address) (s : State) : State := afterLengths base (framed base s)

def atLeaf (base : Address) (s : State) : State := leafInput base (ready base s)

private theorem read_setMem (s : State) (m : Memory) (reg : Reg) :
    (s.setMem m).readReg64 reg = s.readReg64 reg := rfl

private theorem read_setPC (s : State) (pc : Address) (reg : Reg) :
    (s.setPC pc).readReg64 reg = s.readReg64 reg := rfl

private theorem read_setPState (s : State) (ps : PState) (reg : Reg) :
    (s.setPState ps).readReg64 reg = s.readReg64 reg := rfl

private theorem read_write_other (s : State) (dst arg : Reg) (v : Address) (ne : arg ≠ dst) :
    (s.writeReg64 dst v).readReg64 arg = s.readReg64 arg := by
  cases dst <;> cases arg <;>
    simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write] at ne ⊢
  · rename_i a b
    by_cases zero : a = 31#5 <;> by_cases otherZero : b = 31#5 <;> simp_all
  all_goals contradiction

theorem framed_arg (base : Address) (s : State) {arg : Reg}
    (notFP : arg ≠ .x29) (notSP : arg ≠ .sp) :
    (framed base s).readReg64 arg = s.readReg64 arg := by
  rw [framed, read_setPC, read_write_other _ _ _ _ notFP, read_write_other _ _ _ _ notSP, read_setMem]

theorem ready_arg (base : Address) (s : State) {arg : Reg}
    (notA : arg ≠ .x4) (notB : arg ≠ x5) (notFP : arg ≠ .x29) (notSP : arg ≠ .sp) :
    (ready base s).readReg64 arg = s.readReg64 arg := by
  unfold ready afterLengths
  rw [read_setPC, read_setPState, read_write_other _ _ _ _ notB, read_write_other _ _ _ _ notA]
  exact framed_arg base s notFP notSP

theorem atLeaf_arg (base : Address) (s : State) {arg : Reg}
    (notA : arg ≠ .x4) (notB : arg ≠ x5) (notFP : arg ≠ .x29) (notSP : arg ≠ .sp)
    (notLR : arg ≠ .lr) :
    (atLeaf base s).readReg64 arg = s.readReg64 arg := by
  rw [atLeaf, leafInput, read_setPC, read_write_other _ _ _ _ notLR]
  exact ready_arg base s notA notB notFP notSP

private theorem leaf_projection (s : State) (base : Address) :
    (leafInput base s).mem = s.mem ∧ (leafInput base s).status = s.status ∧
      (leafInput base s).sp = s.sp := ⟨rfl,rfl,rfl⟩

private theorem lengths_projection (s : State) (base : Address) :
    (afterLengths base s).mem = s.mem ∧ (afterLengths base s).status = s.status ∧
      (afterLengths base s).sp = s.sp := by
  unfold afterLengths
  exact ⟨rfl,rfl,rfl⟩

private theorem frame_projection_aux (s : State) (m : Memory) (sp pc : Address) :
    let t := (((s.setMem m).writeReg64 .sp sp).writeReg64 .x29 sp).setPC pc
    t.mem = m ∧ t.status = s.status ∧ t.sp = sp := ⟨rfl, rfl, rfl⟩

private theorem frame_projection (s : State) (base : Address) :
    (framed base s).mem = frameMemory s ∧ (framed base s).status = s.status ∧
      (framed base s).sp = frameBase s :=
  frame_projection_aux s (frameMemory s) (frameBase s) (pcAt base 2)

theorem ready_mem (base : Address) (s : State) : (ready base s).mem = frameMemory s :=
  (lengths_projection (framed base s) base).1.trans (frame_projection s base).1

theorem ready_live (base : Address) (s : State) : (ready base s).status = s.status :=
  (lengths_projection (framed base s) base).2.1.trans (frame_projection s base).2.1

theorem atLeaf_mem (base : Address) (s : State) : (atLeaf base s).mem = frameMemory s :=
  (leaf_projection (ready base s) base).1.trans (ready_mem base s)

theorem atLeaf_live (base : Address) (s : State) : (atLeaf base s).status = s.status :=
  (leaf_projection (ready base s) base).2.1.trans (ready_live base s)

theorem atLeaf_sp (base : Address) (s : State) : (atLeaf base s).sp = frameBase s :=
  (leaf_projection (ready base s) base).2.2.trans
    ((lengths_projection (framed base s) base).2.2.trans (frame_projection s base).2.2)

theorem atLeaf_return (base : Address) (s : State) :
    (atLeaf base s).readReg64 .lr = continuation base := by
  rw [atLeaf, leafInput, read_setPC]
  rfl

theorem read_job_words {base : Address} {s : State} (entry : Entry base s)
    (i : Nat) (fit : i + 8 ≤ 48) :
    (frameMemory s).read64 (s.readReg64 .x0 + BitVec.ofNat 64 i) =
      s.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 i) :=
  (frame_preserves entry.frameApartJob |>.subspan fit).read64

theorem atLeaf_descriptor {base : Address} {s : State} (entry : Entry base s) :
    Libp2p.ByteEquality.ARM64.descriptor (atLeaf base s) = Libp2p.ByteEquality.ARM64.descriptor s := by
  have arg : (atLeaf base s).readReg64 .x0 = s.readReg64 .x0 :=
    atLeaf_arg base s (by decide) (by decide) (by decide) (by decide) (by decide)
  have atStart := read_job_words entry 0 (by decide)
  change (frameMemory s).read64 (s.readReg64 .x0 + 0#64) = _ at atStart
  rw [BitVec.add_zero] at atStart
  unfold Libp2p.ByteEquality.ARM64.descriptor
  rw [atLeaf_mem, arg]
  dsimp only
  rw [atStart]
  have w8 : (frameMemory s).read64 (s.readReg64 .x0 + 8) = s.mem.read64 (s.readReg64 .x0 + 8) :=
    read_job_words entry 8 (by decide)
  have w16 : (frameMemory s).read64 (s.readReg64 .x0 + 16) = s.mem.read64 (s.readReg64 .x0 + 16) :=
    read_job_words entry 16 (by decide)
  have w24 : (frameMemory s).read64 (s.readReg64 .x0 + 24) = s.mem.read64 (s.readReg64 .x0 + 24) :=
    read_job_words entry 24 (by decide)
  have w32 : (frameMemory s).read64 (s.readReg64 .x0 + 32) = s.mem.read64 (s.readReg64 .x0 + 32) :=
    read_job_words entry 32 (by decide)
  rw [w8, w16, w24, w32]

theorem compare_lengths {base : Address} {s : State} (entry : Entry base s) :
    leftLength (framed base s) = leftLength s ∧ rightLength (framed base s) = rightLength s := by
  have arg : (framed base s).readReg64 .x0 = s.readReg64 .x0 :=
    framed_arg base s (by decide) (by decide)
  have mem : (framed base s).mem = frameMemory s := rfl
  unfold leftLength rightLength
  rw [arg, mem]
  exact ⟨read_job_words entry 32 (by decide), read_job_words entry 40 (by decide)⟩

theorem entry_to_ready {base : Address} {s : State} (entry : Entry base s) :
    Run base (frameEvents base s ++ lengthEvents base s) s (ready base s) := by
  have framedImage := Agree.comparisonImage (frame_preserves entry.frameApartImage) entry.image
  have front := enter_frame entry.image framedImage
    ((MplexHeader.ARM64.sp_alignment s).mpr entry.leaf.stackAlign)
    entry.frameWrites.1 entry.frameWrites.2 entry.pc entry.leaf.live
  have arg : (framed base s).readReg64 .x0 = s.readReg64 .x0 :=
    framed_arg base s (by decide) (by decide)
  have loadLeft : (framed base s).mem.canRead ((framed base s).readReg64 .x0 + 32#64) 8 = true := by
    rw [arg]
    exact frame_reads _ _ entry.leaf.jobRead.2.2.2.2
  have loadRight : (framed base s).mem.canRead ((framed base s).readReg64 .x0 + 40#64) 8 = true := by
    rw [arg]
    exact frame_reads _ _ entry.rightLengthRead
  have got := check_lengths (s := framed base s) framedImage rfl (by rw [(frame_projection s base).2.1]; exact entry.leaf.live) loadLeft loadRight
  have sameEvents : lengthEvents base (framed base s) = lengthEvents base s := by
    simp only [lengthEvents, arg]
  rw [sameEvents] at got
  exact front.trans got

theorem leaf_entry {base : Address} {s : State} (entry : Entry base s) :
    Libp2p.ByteEquality.ARM64.Entry (callee base) (atLeaf base s) := by
  have a0 := atLeaf_arg base s (arg := .x0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1 := atLeaf_arg base s (arg := .x1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a2 := atLeaf_arg base s (arg := .x2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a3 := atLeaf_arg base s (arg := .x3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have returnPC : (leafInput base s).readReg64 .lr = continuation base := rfl
  have descriptorEq := atLeaf_descriptor entry
  have job : Libp2p.ByteEquality.ARM64.jobRegion (atLeaf base s) =
      Libp2p.ByteEquality.ARM64.jobRegion (leafInput base s) := by
    simp only [Libp2p.ByteEquality.ARM64.jobRegion, a0]
    rfl
  have lhs : Libp2p.ByteEquality.ARM64.leftRegion (atLeaf base s) =
      Libp2p.ByteEquality.ARM64.leftRegion (leafInput base s) := by
    simp only [Libp2p.ByteEquality.ARM64.leftRegion, a1, descriptorEq]
    rfl
  have rhs : Libp2p.ByteEquality.ARM64.rightRegion (atLeaf base s) =
      Libp2p.ByteEquality.ARM64.rightRegion (leafInput base s) := by
    simp only [Libp2p.ByteEquality.ARM64.rightRegion, a2, descriptorEq]
    rfl
  have out : Libp2p.ByteEquality.ARM64.resultRegion (atLeaf base s) =
      Libp2p.ByteEquality.ARM64.resultRegion (leafInput base s) := by
    simp only [Libp2p.ByteEquality.ARM64.resultRegion, a3]
    rfl
  refine
    { pc := by change callee base = callee base + 0#64; rw [BitVec.add_zero]
      live := by rw [atLeaf_live]; exact entry.leaf.live
      image := ?_
      returnOutside := ?_
      stackAlign := ?_
      jobAlign := by rw [a0]; exact entry.leaf.jobAlign
      leftAlign := by rw [a1]; exact entry.leaf.leftAlign
      rightAlign := by rw [a2]; exact entry.leaf.rightAlign
      outputAlign := by rw [a3]; exact entry.leaf.outputAlign
      jobFit := by rw [job]; exact entry.leaf.jobFit
      leftFit := by rw [lhs]; exact entry.leaf.leftFit
      rightFit := by rw [rhs]; exact entry.leaf.rightFit
      outputFit := by rw [out]; exact entry.leaf.outputFit
      outputApartJob := by rw [out, job]; exact entry.leaf.outputApartJob
      outputApartLeft := by rw [out, lhs]; exact entry.leaf.outputApartLeft
      outputApartRight := by rw [out, rhs]; exact entry.leaf.outputApartRight
      outputApartImage := ?_
      jobRead := ?_
      leftRead := ?_
      rightRead := ?_
      outputWrite := ?_ }
  · rw [atLeaf_mem]
    exact Agree.equalImage (frame_preserves entry.frameApartLeaf) entry.leaf.image
  · intro i
    rw [atLeaf_return, ← returnPC]
    exact entry.leaf.returnOutside i
  · rw [atLeaf_sp]
    exact frame_aligned s entry.leaf.stackAlign
  · rw [a3]
    exact entry.leaf.outputApartImage
  · unfold Libp2p.ByteEquality.ARM64.jobReadable
    rw [atLeaf_mem, a0]
    obtain ⟨r0, r1, r2, r3, r4⟩ := entry.leaf.jobRead
    exact ⟨frame_reads _ _ r0, frame_reads _ _ r1, frame_reads _ _ r2,
      frame_reads _ _ r3, frame_reads _ _ r4⟩
  · rw [atLeaf_mem, a1, lhs]
    intro i hi
    apply frame_reads
    exact entry.leaf.leftRead i hi
  · rw [atLeaf_mem, a2, rhs]
    intro i hi
    apply frame_reads
    exact entry.leaf.rightRead i hi
  · rw [atLeaf_mem, a3]
    exact (frame_preserves entry.frameApartOutput).canWrite.trans entry.leaf.outputWrite

def Cleared (s : State) : Prop :=
  s.readReg64 x7 = 0#64 ∧ s.readReg64 x8 = 0#64 ∧ s.readReg64 x9 = 0#64 ∧
    s.pstate = VarintLength.ARM64.compareFlags 0 0

theorem run_equal_branch {base : Address} {s : State} (entry : Entry base s)
    (matching : leftLength s = rightLength s) :
    ∃ t, Run base (frameEvents base s ++ lengthEvents base s ++ [(pcAt base 20, [])] ++
        Libp2p.ByteEquality.ARM64.trace (callee base) (atLeaf base s)) s t ∧
      t.pc = continuation base ∧ t.status = s.status ∧
      t.mem = Libp2p.ByteEquality.ARM64.resultMemory (atLeaf base s) ∧
      t.readReg64 .x0 = Libp2p.ByteEquality.ARM64.expectedStatus (atLeaf base s) ∧
      Libp2p.ByteEquality.ARM64.Preserves (atLeaf base s) t ∧
      ((Libp2p.ByteEquality.ARM64.descriptor s).toJob.Valid → Cleared t) := by
  have first := entry_to_ready entry
  have lengthEq :=  compare_lengths entry
  have pc : (ready base s).pc = pcAt base 20 := by
    simp [ready, afterLengths, State.setPC, lengthEq.1, lengthEq.2, matching]
  have live : (ready base s).status = .Running := by
    rw [ready_live]
    exact entry.leaf.live
  have image : ImageLoaded base (ready base s).mem := by
    rw [ready_mem]
    exact Agree.comparisonImage (frame_preserves entry.frameApartImage) entry.image
  have branch := equal_dispatch image pc live
  obtain ⟨t, run, ret, finalLive, memory, status, clear⟩ :=
    Libp2p.ByteEquality.ARM64.call (leaf_entry entry)
  have calleeRun : Run base (Libp2p.ByteEquality.ARM64.trace (callee base) (atLeaf base s))
      (atLeaf base s) t := by
    have full := Run.callee run (Run.done t)
    simpa only [List.append_nil] using full
  refine ⟨t, (first.trans branch).trans calleeRun, ret.trans (atLeaf_return base s),
    finalLive.trans (atLeaf_live base s), memory, status, run.preserves, fun valid => ?_⟩
  apply clear
  rw [atLeaf_descriptor entry]
  exact valid

end Libp2p.ByteComparison.ARM64
