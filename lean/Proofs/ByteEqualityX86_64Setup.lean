import Proofs.ByteEqualityX86_64Finish

namespace Libp2p.ByteEquality.X86_64

open X86

structure Descriptor where
  leftExtent : Val
  leftOffset : Val
  rightExtent : Val
  rightOffset : Val
  count : Val
  deriving DecidableEq

def descriptor (s : Cpu) : Descriptor :=
  let p := s.regs.rdi
  ⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8), s.mem.readSize .q (p + 16),
   s.mem.readSize .q (p + 24), s.mem.readSize .q (p + 32)⟩

def Descriptor.toJob (j : Descriptor) : Job :=
  ⟨j.leftExtent.toNat, j.leftOffset.toNat, j.rightExtent.toNat, j.rightOffset.toNat, j.count.toNat⟩

def setupSites (j : Descriptor) : List Site :=
  [0, 1, 2, 3] ++ if j.leftExtent.toNat < j.leftOffset.toNat then [] else
  [4, 5, 6, 7] ++ if (j.leftExtent - j.leftOffset).toNat < j.count.toNat then [] else
  [8, 9, 10, 11, 12] ++ if j.rightExtent.toNat < j.rightOffset.toNat then [] else
  [13, 14, 15] ++ if (j.rightExtent - j.rightOffset).toNat < j.count.toNat then [] else
  [16, 17, 18]

theorem valid_iff (j : Descriptor) : j.toJob.Valid ↔
    ¬ j.leftExtent.toNat < j.leftOffset.toNat ∧
    ¬ (j.leftExtent - j.leftOffset).toNat < j.count.toNat ∧
    ¬ j.rightExtent.toNat < j.rightOffset.toNat ∧
    ¬ (j.rightExtent - j.rightOffset).toNat < j.count.toNat := by
  change j.leftOffset.toNat + j.count.toNat ≤ j.leftExtent.toNat ∧
    j.rightOffset.toNat + j.count.toNat ≤ j.rightExtent.toNat ↔ _
  by_cases left : j.leftExtent.toNat < j.leftOffset.toNat
  · omega
  by_cases right : j.rightExtent.toNat < j.rightOffset.toNat
  · omega
  rw [Libp2p.Copy.subtraction_nat _ _ (by omega : j.leftOffset.toNat ≤ j.leftExtent.toNat),
    Libp2p.Copy.subtraction_nat _ _ (by omega : j.rightOffset.toNat ≤ j.rightExtent.toNat)]
  omega

theorem leftGuard {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 0)
    (reject : canonical (sitePC base 36) = true) :
    let j := descriptor s
    ∃ u, Run base [0, 1, 2, 3] s u ∧ u.mem = s.mem ∧ u.ms = none ∧
      u.regs = { s.regs with r8 := j.leftExtent, r9 := j.leftOffset } ∧
      u.rip = sitePC base (if j.leftExtent.toNat < j.leftOffset.toNat then 36 else 4) := by
  obtain ⟨first, pc1, live1, mem1, regs1⟩ := descriptorStep (next := 1) .leftExtent rfl image live pc
  obtain ⟨second, pc2, live2, mem2, regs2⟩ := descriptorStep (next := 2) .leftOffset rfl (mem1 ▸ image) live1 pc1
  obtain ⟨branch, pc3, regs3, mem3, live3⟩ :=
    compareBranch .leftOffset ((mem2.trans mem1) ▸ image) live2 pc2 reject
  refine ⟨_, first.trans (second.trans branch), mem3.trans (mem2.trans mem1), live3, ?_, ?_⟩
  · rw [regs3, regs2, mem1, regs1]
    simp [descriptor, Regs.set]
  · rw [operand_reg, regs2, mem1, regs1] at pc3
    simpa [descriptor, Regs.get, Regs.set] using pc3

theorem leftCountGuard {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 4)
    (reject : canonical (sitePC base 36) = true) :
    let n := s.mem.readSize .q (s.regs.rdi + 32)
    let r := s.regs.r8 - s.regs.r9
    ∃ u, Run base [4, 5, 6, 7] s u ∧ u.mem = s.mem ∧ u.ms = none ∧
      u.regs = { s.regs with r8 := r, r10 := n } ∧
      u.rip = sitePC base (if r.toNat < n.toNat then 36 else 8) := by
  obtain ⟨sub, pc5, live5, mem5, regs5⟩ := registerStep (next := 5) .leftRemaining rfl image live pc
  obtain ⟨read, pc6, live6, mem6, regs6⟩ := descriptorStep (next := 6) .count rfl (mem5 ▸ image) live5 pc5
  obtain ⟨branch, pc7, regs7, mem7, live7⟩ :=
    compareBranch .leftCount ((mem6.trans mem5) ▸ image) live6 pc6 reject
  refine ⟨_, sub.trans (read.trans branch), mem7.trans (mem6.trans mem5), live7, ?_, ?_⟩
  · rw [regs7, regs6, mem5, regs5]
    rfl
  · rw [operand_reg, regs6, mem5, regs5] at pc7
    simpa [Regs.get, Regs.set] using pc7

theorem rightGuard {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 9)
    (reject : canonical (sitePC base 36) = true) :
    let j := descriptor s
    ∃ u, Run base [9, 10, 11, 12] s u ∧ u.mem = s.mem ∧ u.ms = none ∧
      u.regs = { s.regs with r8 := j.rightExtent, r9 := j.rightOffset } ∧
      u.rip = sitePC base (if j.rightExtent.toNat < j.rightOffset.toNat then 36 else 13) := by
  obtain ⟨first, pc1, live1, mem1, regs1⟩ := descriptorStep (next := 10) .rightExtent rfl image live pc
  obtain ⟨second, pc2, live2, mem2, regs2⟩ := descriptorStep (next := 11) .rightOffset rfl (mem1 ▸ image) live1 pc1
  obtain ⟨branch, pc3, regs3, mem3, live3⟩ :=
    compareBranch .rightOffset ((mem2.trans mem1) ▸ image) live2 pc2 reject
  refine ⟨_, first.trans (second.trans branch), mem3.trans (mem2.trans mem1), live3, ?_, ?_⟩
  · rw [regs3, regs2, mem1, regs1]
    simp [descriptor, Regs.set]
  · rw [operand_reg, regs2, mem1, regs1] at pc3
    simpa [descriptor, Regs.get, Regs.set] using pc3

theorem rightCountGuard {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 13)
    (reject : canonical (sitePC base 36) = true) :
    let r := s.regs.r8 - s.regs.r9
    ∃ u, Run base [13, 14, 15] s u ∧ u.mem = s.mem ∧ u.ms = none ∧
      u.regs = { s.regs with r8 := r } ∧
      u.rip = sitePC base (if r.toNat < s.regs.r10.toNat then 36 else 16) := by
  obtain ⟨sub, pc14, live14, mem14, regs14⟩ :=
    registerStep (next := 14) .rightRemaining rfl image live pc
  obtain ⟨branch, pc15, regs15, mem15, live15⟩ :=
    compareBranch .rightCount (mem14 ▸ image) live14 pc14 reject
  refine ⟨_, sub.trans branch, mem15.trans mem14, live15, regs15.trans regs14, ?_⟩
  rw [operand_reg, regs14] at pc15
  simpa [Regs.get, Regs.set] using pc15

theorem finalSetup {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 16) :
    ∃ u, Run base [16, 17, 18] s u ∧ u.mem = s.mem ∧ u.ms = none ∧
      u.rip = sitePC base 19 ∧
      u.regs = { s.regs with rdx := s.regs.rdx + s.regs.r9, r8 := 0, r9 := 0 } := by
  obtain ⟨add, pc17, live17, mem17, regs17⟩ :=
    registerStep (next := 17) .rightBase rfl image live pc
  obtain ⟨z1, pc18, live18, mem18, regs18, _⟩ :=
    clearStep (next := 18) .initAcc rfl (mem17 ▸ image) live17 pc17
  obtain ⟨z2, pc19, live19, mem19, regs19, _⟩ :=
    clearStep (next := 19) .initByte rfl ((mem18.trans mem17) ▸ image) live18 pc18
  refine ⟨_, add.trans (z1.trans z2), mem19.trans (mem18.trans mem17), live19, pc19, ?_⟩
  rw [regs19, regs18, regs17]
  rfl

set_option maxHeartbeats 1600000 in
theorem prepare {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 0)
    (reject : canonical (sitePC base 36) = true) :
    let j := descriptor s
    ∃ u, Run base (setupSites j) s u ∧ u.mem = s.mem ∧ u.ms = none ∧
      u.regs.rsp = s.regs.rsp ∧ u.regs.rcx = s.regs.rcx ∧
      (if j.toJob.Valid then u.rip = sitePC base 19 ∧ u.regs.r10 = j.count ∧
        u.regs.rsi = s.regs.rsi + j.leftOffset ∧ u.regs.rdx = s.regs.rdx + j.rightOffset ∧
        u.regs.r8 = 0#64
       else u.rip = sitePC base 36) := by
  let j := descriptor s
  let p := j.leftExtent.toNat < j.leftOffset.toNat
  let q := (j.leftExtent - j.leftOffset).toNat < j.count.toNat
  let r := j.rightExtent.toNat < j.rightOffset.toNat
  let v := (j.rightExtent - j.rightOffset).toNat < j.count.toNat
  let shape : List Site := [0, 1, 2, 3] ++ if p then [] else
    [4, 5, 6, 7] ++ if q then [] else
    [8, 9, 10, 11, 12] ++ if r then [] else
    [13, 14, 15] ++ if v then [] else [16, 17, 18]
  change ∃ u, Run base shape s u ∧ u.mem = s.mem ∧ u.ms = none ∧
    u.regs.rsp = s.regs.rsp ∧ u.regs.rcx = s.regs.rcx ∧
    (if j.toJob.Valid then u.rip = sitePC base 19 ∧ u.regs.r10 = j.count ∧
      u.regs.rsi = s.regs.rsi + j.leftOffset ∧ u.regs.rdx = s.regs.rdx + j.rightOffset ∧
      u.regs.r8 = 0#64
     else u.rip = sitePC base 36)
  have validity : j.toJob.Valid ↔ ¬ p ∧ ¬ q ∧ ¬ r ∧ ¬ v := valid_iff j
  obtain ⟨a, aRun, aMem, aLive, aRegs, aPC⟩ := leftGuard image live pc reject
  change a.rip = sitePC base (if p then 36 else 4) at aPC
  by_cases pBad : p
  · have fail : ¬ j.toJob.Valid := fun good => (validity.mp good).1 pBad
    refine ⟨a, ?_, aMem, aLive, ?_, ?_, ?_⟩
    · simpa only [shape, if_pos pBad, List.append_nil] using aRun
    · rw [aRegs]
    · rw [aRegs]
    · simpa only [if_neg fail, if_pos pBad] using aPC
  · have at4 : a.rip = sitePC base 4 := by simpa only [if_neg pBad] using aPC
    obtain ⟨b, bRun, bMem, bLive, bRegs, bPC⟩ :=
      leftCountGuard (aMem ▸ image) aLive at4 reject
    have bTotal := bMem.trans aMem
    have bShape : b.rip = sitePC base (if q then 36 else 8) := by
      rw [bPC, aMem, aRegs]
      rfl
    have bState : b.regs = { s.regs with
      r8 := j.leftExtent - j.leftOffset, r9 := j.leftOffset, r10 := j.count } := by
      rw [bRegs, aMem, aRegs]
      rfl
    by_cases qBad : q
    · have fail : ¬ j.toJob.Valid := fun good => (validity.mp good).2.1 qBad
      refine ⟨b, ?_, bTotal, bLive, ?_, ?_, ?_⟩
      · simpa only [shape, if_neg pBad, if_pos qBad, List.append_nil] using aRun.trans bRun
      · rw [bState]
      · rw [bState]
      · simpa only [if_neg fail, if_pos qBad] using bShape
    · have at8 : b.rip = sitePC base 8 := by simpa only [if_neg qBad] using bShape
      obtain ⟨add, pc9, live9, mem9, regs9⟩ :=
        registerStep (next := 9) .leftBase rfl (bTotal ▸ image) bLive at8
      let c := step instructions[8]! b
      have cMem : c.mem = s.mem := mem9.trans bTotal
      obtain ⟨d, dRun, dMem, dLive, dRegs, dPC⟩ :=
        rightGuard (s := c) (cMem ▸ image) live9 pc9 reject
      have dTotal := dMem.trans cMem
      have dShape : d.rip = sitePC base (if r then 36 else 13) := by
        rw [dPC]
        have same : descriptor c = j := by
          unfold descriptor
          rw [cMem, show c.regs = _ from regs9, bState]
          rfl
        rw [same]
      have dState : d.regs = { s.regs with
        r8 := j.rightExtent, r9 := j.rightOffset,
        r10 := j.count, rsi := s.regs.rsi + j.leftOffset } := by
        have same : descriptor c = j := by
          unfold descriptor
          rw [cMem, show c.regs = _ from regs9, bState]
          rfl
        rw [dRegs, same, show c.regs = _ from regs9, bState]
        rfl
      by_cases rBad : r
      · have fail : ¬ j.toJob.Valid := fun good => (validity.mp good).2.2.1 rBad
        refine ⟨d, ?_, dTotal, dLive, ?_, ?_, ?_⟩
        · simpa only [shape, if_neg pBad, if_neg qBad, if_pos rBad, List.append_nil] using aRun.trans (bRun.trans (add.trans dRun))
        · rw [dState]
        · rw [dState]
        · simpa only [if_neg fail, if_pos rBad] using dShape
      · have at13 : d.rip = sitePC base 13 := by simpa only [if_neg rBad] using dShape
        obtain ⟨e, eRun, eMem, eLive, eRegs, ePC⟩ :=
          rightCountGuard (dTotal ▸ image) dLive at13 reject
        have eTotal := eMem.trans dTotal
        have eShape : e.rip = sitePC base (if v then 36 else 16) := by
          rw [ePC, dState]
        have eState : e.regs = { s.regs with
          r8 := j.rightExtent - j.rightOffset,
          r9 := j.rightOffset, r10 := j.count, rsi := s.regs.rsi + j.leftOffset } := by
          rw [eRegs, dState]
        by_cases vBad : v
        · have fail : ¬ j.toJob.Valid := fun good => (validity.mp good).2.2.2 vBad
          refine ⟨e, ?_, eTotal, eLive, ?_, ?_, ?_⟩
          · simpa only [shape, if_neg pBad, if_neg qBad, if_neg rBad, if_pos vBad, List.append_nil] using
              aRun.trans (bRun.trans (add.trans (dRun.trans eRun)))
          · rw [eState]
          · rw [eState]
          · simpa only [if_neg fail, if_pos vBad] using eShape
        · have good := validity.mpr ⟨pBad, qBad, rBad, vBad⟩
          have at16 : e.rip = sitePC base 16 := by simpa only [if_neg vBad] using eShape
          obtain ⟨f, fRun, fMem, fLive, fPC, fRegs⟩ := finalSetup (eTotal ▸ image) eLive at16
          refine ⟨f, ?_, fMem.trans eTotal, fLive, ?_, ?_, ?_⟩
          · simpa only [shape, if_neg pBad, if_neg qBad, if_neg rBad, if_neg vBad] using
              aRun.trans (bRun.trans (add.trans (dRun.trans (eRun.trans fRun))))
          · rw [fRegs, eState]
          · rw [fRegs, eState]
          · rw [if_pos good, fPC, fRegs, eState]
            exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Libp2p.ByteEquality.X86_64
