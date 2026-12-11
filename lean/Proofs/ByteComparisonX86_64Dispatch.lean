import Proofs.ByteComparisonX86_64Steps
import Proofs.ByteComparison

namespace Libp2p.ByteComparison.X86_64

open X86
open ByteEquality.X86_64 (descriptor)

private theorem read_reg (s : Cpu) (r : GPR) :
    operandValue s (.reg r) = s.regs.get r := ByteEquality.X86_64.operand_reg s r

def rightLength (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 40#64)

def job (s : Cpu) : Job := ⟨(descriptor s).toJob, (rightLength s).toNat⟩

theorem dispatch {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 0)
    (canonicalLink : canonical (sitePC base 20) = true) :
    ∃ t, Run base [0, 1, 2, 3, 4] s t ∧
      t.rip = sitePC base (if (descriptor s).count = rightLength s then 20 else 5) ∧
      t.mem = s.mem ∧ t.ms = none ∧
      t.regs = {s.regs with rsp := s.regs.rsp - 8#64, r8 := (descriptor s).count, r9 := rightLength s} := by
  let a := step instructions[0]! s
  obtain ⟨aPC, aRegs, aMem, aLive⟩ := enterFrame s live
  have aNext : a.rip = sitePC base 1 := aPC.trans (pc ▸ fallThrough base 4 (by decide))
  have aRun := single 0 image live pc
  obtain ⟨bRun, bPC, bLive, bMem, bRegs⟩ :=
    descriptorStep (next := 2) .leftLength (by decide) (aMem ▸ image) aLive aNext
  let b := step instructions[1]! a
  have bMem' : b.mem = s.mem := bMem.trans aMem
  obtain ⟨cRun, cPC, cLive, cMem, cRegs⟩ :=
    descriptorStep (next := 3) .rightLength (by decide) (bMem' ▸ image) bLive bPC
  let c := step instructions[2]! b
  let d := step instructions[3]! c
  obtain ⟨dPC, dRegs, dMem, dLive, _, z⟩ := compareEffect .lengths c cLive
  have dNext : d.rip = sitePC base 4 := dPC.trans (cPC ▸ fallThrough base 3 (by decide))
  have dRun := single 3 ((cMem.trans bMem') ▸ image) cLive cPC
  have memory : d.mem = s.mem := dMem.trans (cMem.trans bMem')
  obtain ⟨tRun, tPC, tRegs, tMem, tLive⟩ := branchStep .lengths
    (memory ▸ image) dLive dNext canonicalLink
  have regs : c.regs = {s.regs with rsp := s.regs.rsp - 8#64, r8 := (descriptor s).count, r9 := rightLength s} := by
    change c.regs = b.regs.set .r9 (b.mem.readSize .q (b.regs.rdi + 40#64)) at cRegs
    change b.regs = a.regs.set .r8 (a.mem.readSize .q (a.regs.rdi + 32#64)) at bRegs
    change a.regs = _ at aRegs
    change a.mem = s.mem at aMem
    rw [cRegs, bMem', bRegs, aMem, aRegs]
    rfl
  have condition : Cc.eval .e d.flags = (rightLength s == (descriptor s).count) := by
    change d.flags.zf = _
    change d.flags.zf = (c.regs.get .r9 == operandValue c (.reg .r8)) at z
    rw [z, read_reg]
    change (c.regs.get .r9 == c.regs.get .r8) = _
    rw [regs]
    rfl
  refine ⟨_, aRun.trans (bRun.trans (cRun.trans (dRun.trans tRun))), ?_, tMem.trans memory, tLive,
    tRegs.trans (dRegs.trans regs)⟩
  rw [tPC]
  change sitePC base (if Cc.eval .e d.flags then 20 else 5) = _
  rw [condition]
  by_cases equal : (descriptor s).count = rightLength s
  · simp [equal]
  · simp [equal, Ne.symm equal]

inductive GuardSide where
  | left
  | right
  deriving DecidableEq

def GuardSide.readSite : GuardSide → Site
  | .left => 5
  | .right => 10

def GuardSide.subSite : GuardSide → Site
  | .left => 6
  | .right => 11

def GuardSide.carrySite : GuardSide → Site
  | .left => 7
  | .right => 12

def GuardSide.cmpSite : GuardSide → Site
  | .left => 8
  | .right => 13

def GuardSide.lenSite : GuardSide → Site
  | .left => 9
  | .right => 14

def GuardSide.nextSite : GuardSide → Site
  | .left => 10
  | .right => 15

def GuardSide.loadWidth : GuardSide → Nat
  | .left => 3
  | .right => 4

def GuardSide.extentOff : GuardSide → Val
  | .left => 0
  | .right => 16

def GuardSide.startOff : GuardSide → Val
  | .left => 8
  | .right => 24

def GuardSide.lenReg : GuardSide → GPR
  | .left => .r8
  | .right => .r9

def GuardSide.extent (side : GuardSide) (s : Cpu) : Val :=
  s.mem.readSize .q (s.regs.rdi + side.extentOff)

def GuardSide.offset (side : GuardSide) (s : Cpu) : Val :=
  s.mem.readSize .q (s.regs.rdi + side.startOff)

def GuardSide.failedOffset (side : GuardSide) (s : Cpu) : Prop :=
  (side.extent s).toNat < (side.offset s).toNat

instance (side : GuardSide) (s : Cpu) : Decidable (side.failedOffset s) :=
  inferInstanceAs (Decidable (_ < _))

def GuardSide.failedLength (side : GuardSide) (s : Cpu) : Prop :=
  (side.extent s - side.offset s).toNat < (s.regs.get side.lenReg).toNat

instance (side : GuardSide) (s : Cpu) : Decidable (side.failedLength s) :=
  inferInstanceAs (Decidable (_ < _))

def GuardSide.sites (side : GuardSide) (s : Cpu) : List Site :=
  [side.readSite, side.subSite, side.carrySite] ++
    if side.failedOffset s then [] else [side.cmpSite, side.lenSite]

def GuardSide.finalSite (side : GuardSide) (s : Cpu) : Site :=
  if side.failedOffset s ∨ side.failedLength s then 18 else side.nextSite

theorem sideGuard {base : Val} {s : Cpu} (side : GuardSide)
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = sitePC base side.readSite) (reject : canonical (sitePC base 18) = true) :
    ∃ t, Run base (side.sites s) s t ∧ t.rip = sitePC base (side.finalSite s) ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs = {s.regs with r10 := side.extent s - side.offset s} := by
  have load : DescriptorLoad side.readSite .r10 side.extentOff side.loadWidth := by
    cases side
    · exact .leftExtent
    · exact .rightExtent
  have sub : Subtract side.subSite side.startOff := by
    cases side
    · exact .left
    · exact .right
  have offBranch : Branch side.carrySite 18 side.cmpSite .b (if side = .left then 27 else 12) := by
    cases side
    · exact .leftOffset
    · exact .rightOffset
  have lenCmp : Compare side.cmpSite .r10 (.reg side.lenReg) 3 := by
    cases side
    · exact .leftCount
    · exact .rightCount
  have lenBranch : Branch side.lenSite 18 side.nextSite .b (if side = .left then 22 else 7) := by
    cases side
    · exact .leftCount
    · exact .rightCount
  let a := step instructions[side.readSite.val]! s
  let b := step instructions[side.subSite.val]! a
  let c := step instructions[side.carrySite.val]! b
  obtain ⟨ar, ap, al, am, ag⟩ := descriptorStep (next := side.subSite) load (by cases side <;> rfl) image live pc
  obtain ⟨bp, bg, bm, bl, carry⟩ := subtractEffect sub a al
  have bp' : b.rip = sitePC base side.carrySite := bp.trans (ap ▸ fallThrough (a := side.subSite) (b := side.carrySite) base 4 (by cases side <;> rfl))
  have br := single side.subSite (am ▸ image) al ap
  have bm' : b.mem = s.mem := bm.trans am
  have bRegs : b.regs = {s.regs with r10 := side.extent s - side.offset s} := by
    change b.regs = {a.regs with r10 := a.regs.r10 - a.mem.readSize .q (a.regs.rdi + side.startOff)} at bg
    change a.regs = s.regs.set .r10 (side.extent s) at ag
    change a.mem = s.mem at am
    rw [bg, am, ag]
    rfl
  have offsetFlag : Cc.eval .b b.flags = decide (side.failedOffset s) := by
    change b.flags.cf = _
    change b.flags.cf = decide (a.regs.r10.toNat < (side.offset a).toNat) at carry
    change a.regs = s.regs.set .r10 (side.extent s) at ag
    change a.mem = s.mem at am
    rw [carry, GuardSide.offset, am, ag]
    rfl
  obtain ⟨cr, cp, cg, cm, cl⟩ := branchStep offBranch (bm' ▸ image) bl bp' reject
  have cm' : c.mem = s.mem := cm.trans bm'
  have cg' : c.regs = {s.regs with r10 := side.extent s - side.offset s} := cg.trans bRegs
  by_cases short : side.failedOffset s
  · have ret : c.rip = sitePC base 18 := by rw [cp]; change sitePC base (if Cc.eval .b b.flags then 18 else side.cmpSite) = _; simp [offsetFlag, short]
    refine ⟨c, ?_, ?_, cl, cm', cg'⟩
    · simpa only [GuardSide.sites, if_pos short, List.append_nil] using ar.trans (br.trans cr)
    · simp [GuardSide.finalSite, short, ret]
  · have cmpPC : c.rip = sitePC base side.cmpSite := by rw [cp]; change sitePC base (if Cc.eval .b b.flags then 18 else side.cmpSite) = _; simp [offsetFlag, short]
    let d := step instructions[side.cmpSite.val]! c
    obtain ⟨dp, dg, dm, dl, under, _⟩ := compareEffect lenCmp c cl
    have dp' : d.rip = sitePC base side.lenSite := dp.trans (cmpPC ▸ fallThrough (a := side.cmpSite) (b := side.lenSite) base 3 (by cases side <;> rfl))
    have dr := single side.cmpSite (cm' ▸ image) cl cmpPC
    have dm' : d.mem = s.mem := dm.trans cm'
    have dFlag : Cc.eval .b d.flags = decide (side.failedLength s) := by
      change d.flags.cf = _
      change d.flags.cf = decide ((c.regs.get .r10).toNat < (operandValue c (.reg side.lenReg)).toNat) at under
      rw [under, read_reg]
      change decide ((c.regs.get .r10).toNat < (c.regs.get side.lenReg).toNat) = _
      rw [cg']
      cases side <;> rfl
    obtain ⟨er, ep, eg, em, el⟩ := branchStep lenBranch (dm' ▸ image) dl dp' reject
    refine ⟨_, ?_, ?_, el, em.trans dm', eg.trans (dg.trans cg')⟩
    · simpa only [GuardSide.sites, if_neg short, List.append_assoc] using ar.trans (br.trans (cr.trans (dr.trans er)))
    · rw [ep]
      change sitePC base (if Cc.eval .b d.flags then 18 else side.nextSite) = _
      rw [dFlag]
      by_cases bad : side.failedLength s <;> simp [GuardSide.finalSite, short, bad]

end Libp2p.ByteComparison.X86_64
