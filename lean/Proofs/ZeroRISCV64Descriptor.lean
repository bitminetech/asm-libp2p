import Proofs.ZeroRISCV64FramedSteps

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word DataAccess)

def DescriptorReads (inputs : List Region) (job : Address) : Prop :=
  ∀ offset : BitVec 12, offset ∈ [0, 8, 16] →
    let a := job + sign_extend (m := 64) offset
    (∃ r ∈ inputs, Span r a 8) ∧ a.toNat % 8 = 0

def descriptorWord (p : Placement) (s : Machine) (job : Address) (offset : BitVec 12) : Word :=
  extend_value false (mappedBytes (p.view s) (job + sign_extend (m := 64) offset) 8)

def descriptorAccess (job : Address) (offset : BitVec 12) : DataAccess :=
  ⟨job + sign_extend (m := 64) offset, 8, false⟩

def readJob (p : Placement) (s : Machine) (job : Address) : WordJob :=
  ⟨descriptorWord p s job 0, descriptorWord p s job 8, descriptorWord p s job 16⟩

def validationTrace (j : WordJob) : List Index :=
  [0, 1, 2] ++ if j.extent.toNat < j.offset.toNat then [] else [3, 4, 5]

def validationAccess (j : WordJob) (job : Address) : List DataAccess :=
  ([0, 8] ++ if j.extent.toNat < j.offset.toNat then [] else [16]).map (descriptorAccess job)

@[simp] theorem linearGet (base : Address) (i : Index) (r : GPR) (v : Word) (s : Machine) :
    r.get (linearState base i r v s) = some v := by
  simp [linearState, GPR.getPC, GPR.getSet]

theorem linearOther {r q : GPR} (apart : q ≠ r) (base : Address) (i : Index) (v : Word) (s : Machine) :
    q.get (linearState base i r v s) = q.get s := by
  simp [linearState, staged, GPR.getPC, GPR.getNext, GPR.getSetOther apart]

theorem linearPC {base : Address} {i j : Index} {r : GPR} {v : Word} {s : Machine}
    (next : sequentialTarget base i = sitePC base j) :
    (linearState base i r v s).regs.get? .PC = some (sitePC base j) := by
  unfold linearState
  rw [read_put, next]

set_option maxHeartbeats 2500000 in
theorem descriptorPrefix {p : Placement} {base job dst : Address} {s : Machine}
    {inputs : List Region} {output : Region}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : s.regs.get? .PC = some (sitePC base 0)) (arg : GPR.descriptor.get s = some job)
    (state : GPR.source.get s = some dst) (reads : DescriptorReads inputs job) :
    let j := readJob p s job
    ∃ t, LocalAccess p base inputs output (validationTrace j) (validationAccess j job) s t ∧
      Frame p output s t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (sitePC base (if valid j then 6 else 22)) ∧
      GPR.source.get t = some dst ∧ GPR.destOffset.get t = some j.offset ∧
      (valid j = true → GPR.sourceOffset.get t = some j.count) := by
  let j := readJob p s job
  change ∃ t, LocalAccess p base inputs output (validationTrace j) (validationAccess j job) s t ∧
      Frame p output s t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (sitePC base (if valid j then 6 else 22)) ∧
      GPR.source.get t = some dst ∧ GPR.destOffset.get t = some j.offset ∧
      (valid j = true → GPR.sourceOffset.get t = some j.count)
  let a := linearState base 0 .count j.extent s
  let b := linearState base 1 .destOffset j.offset a
  have firstRead := reads 0 (by simp)
  obtain ⟨loadA, frameA⟩ := (Frame.refl p output s).load boundary code pc
    (dst := .count) .extent arg rfl firstRead.1 firstRead.2 rfl
  have pcA : a.regs.get? .PC = some (sitePC base 1) := linearPC (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have argA : GPR.descriptor.get a = some job := (linearOther (by decide) ..).trans arg
  have secondRead := reads 8 (by simp)
  obtain ⟨loadB, frameB⟩ := frameA.load boundary code pcA
    (dst := .destOffset) .offset argA rfl secondRead.1 secondRead.2 rfl
  have pcB : b.regs.get? .PC = some (sitePC base 2) := linearPC (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have extentB : GPR.count.get b = some j.extent := by rw [linearOther (by decide : GPR.count ≠ .destOffset)]; exact linearGet ..
  have offsetB : GPR.destOffset.get b = some j.offset := linearGet ..
  have stateB : GPR.source.get b = some dst := by
    rw [linearOther (by decide : GPR.source ≠ .destOffset)]
    exact (linearOther (by decide : GPR.source ≠ .count) ..).trans state
  have first := (LocalAccess.single loadA (loadAccess .extent arg)).append
    (LocalAccess.single loadB (loadAccess .offset argA))
  obtain ⟨guard, framed⟩ := frameB.branchCompare boundary code pcB
    (left := .count) (right := .destOffset) .offset extentB offsetB
  by_cases short : j.extent.toNat < j.offset.toNat
  · have bad : valid j = false := by
      have no : ¬j.offset ≤ j.extent := by change ¬j.offset.toNat ≤ j.extent.toNat; omega
      simp [valid, no]
    let t := branchState base 2 22 b
    have step : LocalAt p base inputs output 2 b t := by
      simpa [testedState, short, t] using guard
    have frame : Frame p output s t := frameB.branch base 2 22
    have trail := first.append ((LocalRun.single step).accessFree (by intro i member; have eq := List.mem_singleton.mp member; subst i; exact True.intro))
    refine ⟨t, ?_, frame, rfl, ?_, ?_, ?_, fun h => by rw [bad] at h; cases h⟩
    · simpa only [validationTrace, validationAccess, if_pos short, List.append_nil] using trail
    · simpa [bad, t, branchState] using read_put (put (staged base 2 b) .nextPC (sitePC base 22)) .PC (sitePC base 22)
    · simpa [t, branchState, staged, GPR.getPC, GPR.getNext] using stateB
    · simpa [t, branchState, staged, GPR.getPC, GPR.getNext] using offsetB
  · let c := fallthrough base 2 b
    have step : LocalAt p base inputs output 2 b c := by
      simpa [testedState, short, c] using guard
    have frameC : Frame p output s c := (frameB.staged base 2).put .PC _ rfl
    have front := first.append ((LocalRun.single step).accessFree (by intro i member; have eq := List.mem_singleton.mp member; subst i; exact True.intro))
    have pcC : c.regs.get? .PC = some (sitePC base 3) := by
      unfold c fallthrough
      rw [read_put, sequentialTarget, sitePC, sitePC, BitVec.add_assoc]
      rfl
    have getC (q : GPR) : q.get c = q.get b := by simp [c, fallthrough, staged, GPR.getPC, GPR.getNext]
    let left := j.extent - j.offset
    let d := linearState base 3 .count left c
    obtain ⟨sub, frameD⟩ := frameC.binary boundary code pcC
      (left := .count) (right := .destOffset) (dst := .count) .capacity
      ((getC _).trans extentB) ((getC _).trans offsetB) rfl
    have pcD : d.regs.get? .PC = some (sitePC base 4) := linearPC (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
    have argD : GPR.descriptor.get d = some job := by
      rw [linearOther (by decide : GPR.descriptor ≠ .count), getC,
        linearOther (by decide : GPR.descriptor ≠ .destOffset)]
      exact argA
    let e := linearState base 4 .sourceOffset j.count d
    have read16 := reads 16 (by simp)
    obtain ⟨loadCount, frameE⟩ := frameD.load boundary code pcD
      (dst := .sourceOffset) .count argD rfl read16.1 read16.2 rfl
    have pcE : e.regs.get? .PC = some (sitePC base 5) := linearPC (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
    have capE : GPR.count.get e = some left := by
      rw [linearOther (by decide : GPR.count ≠ .sourceOffset)]
      exact linearGet ..
    have countE : GPR.sourceOffset.get e = some j.count := linearGet ..
    let t := testedState base 5 22 (decide (left.toNat < j.count.toNat)) e
    obtain ⟨check, frameT⟩ := frameE.branchCompare boundary code pcE
      (left := .count) (right := .sourceOffset) .count capE countE
    have same (q : GPR) : q.get t = q.get e := testedState_get
    have size : j.offset ≤ j.extent := by change j.offset.toNat ≤ j.extent.toNat; omega
    have fits : valid j = decide (j.count.toNat ≤ left.toNat) := by simp [valid, size, BitVec.le_def, left]
    have trail := front.append (((LocalRun.single sub).accessFree (by intro i member; have eq := List.mem_singleton.mp member; subst i; exact True.intro)).append
      ((LocalAccess.single loadCount (loadAccess .count argD)).append
      ((LocalRun.single check).accessFree (by intro i member; have eq := List.mem_singleton.mp member; subst i; exact True.intro))))
    refine ⟨t, ?_, frameT, ?_, ?_, ?_, ?_, fun _ => (same _).trans countE⟩
    · simpa only [validationTrace, validationAccess, if_neg short] using trail
    · change t.mem = e.mem
      unfold t testedState
      split <;> rfl
    · rw [fits]
      by_cases small : left.toNat < j.count.toNat
      · have no : ¬j.count.toNat ≤ left.toNat := by omega
        simp [t, testedState, small, no, branchState, read_put]
      · have yes : j.count.toNat ≤ left.toNat := by omega
        simp [t, testedState, small, yes, fallthrough, read_put, sequentialTarget, sitePC, BitVec.add_assoc]
        rfl
    · rw [same, linearOther (by decide : GPR.source ≠ .sourceOffset),
        linearOther (by decide : GPR.source ≠ .count), getC]
      exact stateB
    · rw [same, linearOther (by decide : GPR.destOffset ≠ .sourceOffset),
        linearOther (by decide : GPR.destOffset ≠ .count), getC]
      exact offsetB

end Libp2p.Zero.RISCV64
