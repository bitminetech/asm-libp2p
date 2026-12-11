import Proofs.ByteEqualityX86_64Entry

namespace Libp2p.ByteEquality.X86_64

open X86

theorem byteBranch {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 19)
    (canJump : canonical (sitePC base 28) = true) :
    let t := step instructions[20]! (step instructions[19]! s)
    Run base [19, 20] s t ∧
      t.rip = sitePC base (if s.regs.r10 = 0#64 then 28 else 21) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  let tested := step instructions[19]! s
  obtain ⟨atPC, regs, mem, running, zero⟩ := testEffect .byteCount s live
  have testPC : tested.rip = sitePC base 20 := by
    change tested.rip = s.rip + 3#64 at atPC
    rw [atPC, pc]
    exact fallThrough base 3 rfl
  obtain ⟨jump, rip, sameRegs, sameMem, alive⟩ :=
    branchStep .byte (s := tested) (mem ▸ image) running testPC canJump
  change tested.flags.zf = (s.regs.r10 == 0#64) at zero
  have effect : Cc.eval .e tested.flags = decide (s.regs.r10 = 0#64) := by
    rw [show Cc.eval .e tested.flags = tested.flags.zf by rfl, zero]
    exact Bool.eq_iff_iff.mpr (by simp)
  simp only [effect, decide_eq_true_eq] at rip
  exact ⟨(single 19 image live pc).trans jump, rip, sameRegs.trans regs, sameMem.trans mem, alive⟩

theorem jumpBack (s : Cpu) (site : Site) (displacement : Val)
    (instruction : instructions[site.val]! = ⟨.jmp (.rel displacement), 2⟩)
    (running : s.ms = none) (valid : canonical (s.rip + 2#64 + displacement) = true) :
    let t := step instructions[site.val]! s
    t.rip = s.rip + 2#64 + displacement ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  dsimp only
  rw [instruction]
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, valid]

theorem bytePass {base : Val} {s : Cpu} (acc : BitVec 8)
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base 19) (nonzero : s.regs.r10 ≠ 0#64)
    (prior : s.regs.r8 = acc.zeroExtend 64)
    (doneCanonical : canonical (sitePC base 28) = true)
    (loopCanonical : canonical (sitePC base 19) = true) :
    ∃ t, Run base [19, 20, 21, 22, 23, 24, 25, 26, 27] s t ∧
      t.rip = sitePC base 19 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = { s.regs with
        rsi := s.regs.rsi + 1, rdx := s.regs.rdx + 1,
        r10 := s.regs.r10 - 1,
        r8 := (acc ||| (s.mem.read s.regs.rsi ^^^ s.mem.read s.regs.rdx)).zeroExtend 64,
        r9 := (s.mem.read s.regs.rsi ^^^ s.mem.read s.regs.rdx).zeroExtend 64 } := by
  let a := step instructions[20]! (step instructions[19]! s)
  let b := step instructions[21]! a
  let c := step instructions[22]! b
  let d := step instructions[23]! c
  let e := step instructions[24]! d
  let f := step instructions[25]! e
  let g := step instructions[26]! f
  obtain ⟨front, aPC, aRegs, aMem, aLive⟩ := byteBranch image live entry doneCanonical
  change a.rip = _ at aPC
  simp only [if_neg nonzero] at aPC
  have load := single 21 (aMem ▸ image) aLive aPC
  obtain ⟨bRegs, bMem, bRip, bLive⟩ := readLeft a aLive
  have bPC : b.rip = sitePC base 22 := by rw [show b.rip = _ from bRip, aPC]; exact fallThrough base 4 rfl
  have bValue : b.regs.r9 = (b.mem.read b.regs.rsi).zeroExtend 64 := by rw [show b.regs = _ from bRegs, bMem]
  have mix := single 22 (bMem ▸ aMem ▸ image) bLive bPC
  obtain ⟨cRegs, cMem, cRip, cLive⟩ := xorRight b bLive bValue
  have cPC : c.rip = sitePC base 23 := by rw [show c.rip = _ from cRip, bPC]; exact fallThrough base 3 rfl
  have cOld : c.regs.r8 = acc.zeroExtend 64 := by
    rw [show c.regs = _ from cRegs, show b.regs = _ from bRegs, aRegs]
    exact prior
  let delta := s.mem.read s.regs.rsi ^^^ s.mem.read s.regs.rdx
  have cNew : c.regs.r9 = delta.zeroExtend 64 := by
    rw [show c.regs = _ from cRegs, bMem, aMem, show b.regs = _ from bRegs, aRegs]
  have combine := single 23 (cMem ▸ bMem ▸ aMem ▸ image) cLive cPC
  obtain ⟨dRegs, dMem, dRip, dLive⟩ := accumulate c cLive acc delta cOld cNew
  have dPC : d.rip = sitePC base 24 := by rw [show d.rip = _ from dRip, cPC]; exact fallThrough base 3 rfl
  have advanceL := single 24 (dMem ▸ cMem ▸ bMem ▸ aMem ▸ image) dLive dPC
  obtain ⟨eRegs, eMem, eRip, eLive⟩ := advanceLeft d dLive
  have ePC : e.rip = sitePC base 25 := by rw [show e.rip = _ from eRip, dPC]; exact fallThrough base 3 rfl
  have advanceR := single 25 (eMem ▸ dMem ▸ cMem ▸ bMem ▸ aMem ▸ image) eLive ePC
  obtain ⟨fRegs, fMem, fRip, fLive⟩ := advanceRight e eLive
  have fPC : f.rip = sitePC base 26 := by rw [show f.rip = _ from fRip, ePC]; exact fallThrough base 3 rfl
  have shrink := single 26 (fMem ▸ eMem ▸ dMem ▸ cMem ▸ bMem ▸ aMem ▸ image) fLive fPC
  obtain ⟨gRegs, gMem, gRip, gLive⟩ := recedeCount f fLive
  have gPC : g.rip = sitePC base 27 := by rw [show g.rip = _ from gRip, fPC]; exact fallThrough base 3 rfl
  have back : g.rip + 2#64 + (-26 : Val) = sitePC base 19 := by
    rw [gPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have jump := single 27 (gMem ▸ fMem ▸ eMem ▸ dMem ▸ cMem ▸ bMem ▸ aMem ▸ image) gLive gPC
  obtain ⟨rip, regs, mem, running⟩ := jumpBack g 27 (-26 : Val) rfl gLive (back ▸ loopCanonical)
  refine ⟨_, front.trans (load.trans (mix.trans (combine.trans (advanceL.trans
    (advanceR.trans (shrink.trans jump)))))), rip.trans back, running, ?_, ?_⟩
  · exact mem.trans (gMem.trans (fMem.trans (eMem.trans (dMem.trans (cMem.trans (bMem.trans aMem))))))
  · rw [regs, gRegs, fRegs, eRegs, dRegs, cRegs, bRegs, aRegs, bMem, aMem]

def loopSites : List Site := [19, 20, 21, 22, 23, 24, 25, 26, 27]

def byteAt (mem : Mem) (origin : Val) (i : Nat) : BitVec 8 :=
  mem.read (origin + BitVec.ofNat 64 i)

theorem repeatPass {base originL originR : Val} {s : Cpu} (start n : Nat)
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base 19) (enough : n ≤ s.regs.r10.toNat)
    (ptrL : s.regs.rsi = originL + BitVec.ofNat 64 start)
    (ptrR : s.regs.rdx = originR + BitVec.ofNat 64 start)
    (acc : s.regs.r8 = (prefixDifference (byteAt s.mem originL) (byteAt s.mem originR) start).zeroExtend 64)
    (doneCanonical : canonical (sitePC base 28) = true)
    (loopCanonical : canonical (sitePC base 19) = true) :
    ∃ t, Run base ((List.replicate n loopSites).flatten) s t ∧
      t.rip = sitePC base 19 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rsi = originL + BitVec.ofNat 64 (start + n) ∧
      t.regs.rdx = originR + BitVec.ofNat 64 (start + n) ∧
      t.regs.r10.toNat = s.regs.r10.toNat - n ∧
      t.regs.r8 = (prefixDifference (byteAt s.mem originL) (byteAt s.mem originR) (start + n)).zeroExtend 64 ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rcx = s.regs.rcx ∧ t.regs.rsp = s.regs.rsp := by
  induction n generalizing start s with
  | zero => exact ⟨s, .refl s, entry, live, rfl, ptrL, ptrR, rfl, acc, rfl, rfl, rfl⟩
  | succ n ih =>
    have nonzero : s.regs.r10 ≠ 0#64 := by
      intro empty
      rw [empty] at enough
      change n + 1 ≤ 0 at enough
      omega
    obtain ⟨u, one, pc, alive, mem, regs⟩ :=
      bytePass _ image live entry nonzero acc doneCanonical loopCanonical
    have shortened : u.regs.r10.toNat = s.regs.r10.toNat - 1 := by
      rw [regs]
      apply Libp2p.Copy.subtraction_nat
      change 1 ≤ _
      omega
    have left : u.regs.rsi = originL + BitVec.ofNat 64 (start + 1) := by
      rw [regs]
      change s.regs.rsi + 1 = _
      rw [ptrL, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have right : u.regs.rdx = originR + BitVec.ofNat 64 (start + 1) := by
      rw [regs]
      change s.regs.rdx + 1 = _
      rw [ptrR, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have accNext : u.regs.r8 =
        (prefixDifference (byteAt u.mem originL) (byteAt u.mem originR) (start + 1)).zeroExtend 64 := by
      rw [regs, ptrL, ptrR, mem, prefixDifference, byteAt, byteAt]
    obtain ⟨t, rest, endPC, endLive, endMem, lEnd, rEnd, remain, accEnd, job, out, stack⟩ :=
      ih (start + 1) (mem ▸ image) alive pc (by rw [shortened]; omega) left right accNext
    refine ⟨t, one.trans rest, endPC, endLive, endMem.trans mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [show start + (n + 1) = start + 1 + n by omega] using lEnd
    · simpa only [show start + (n + 1) = start + 1 + n by omega] using rEnd
    · rw [remain, shortened]
      omega
    · simpa only [mem, show start + (n + 1) = start + 1 + n by omega] using accEnd
    · rw [job, regs]
    · rw [out, regs]
    · rw [stack, regs]

end Libp2p.ByteEquality.X86_64
