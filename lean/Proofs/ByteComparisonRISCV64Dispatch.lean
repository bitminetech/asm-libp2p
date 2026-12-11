import Proofs.ByteComparisonRISCV64Descriptor

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR)
open ByteEquality.RISCV64 (descriptorWord)

@[simp] theorem linearGet (base : Address) (i : Index) (s : Machine) (dst : GPR) (v : Address) :
    dst.get (linearState base i s dst v) = some v := by
  simp [linearState, staged, GPR.getPC, GPR.getSet]

theorem linearOther {r dst : GPR} (apart : r ≠ dst) (base : Address) (i : Index)
    (s : Machine) (v : Address) : r.get (linearState base i s dst v) = r.get s := by
  simp [linearState, staged, GPR.getPC, GPR.getNext, GPR.getSetOther apart]

theorem linearPC (base : Address) (i : Index) (s : Machine) (dst : GPR) (v : Address) :
    (linearState base i s dst v).regs.get? .PC = some (sequentialTarget base i) := read_put _ _ _

set_option Elab.async false
set_option maxRecDepth 4000
theorem dispatch {p : Placement} {base job : Address} {s t : Machine} {writes regions : List Region}
    (boundary : Boundary p s base writes) (frame : Frame p writes s t)
    (access : DescriptorAccess p s job) (protectedJob : (⟨job, 48⟩ : Region) ∈ regions)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 2)) (arg : GPR.descriptor.get t = some job) :
    let n := descriptorWord p t job 32
    let m := descriptorWord p t job 40
    let a := linearState base 2 t .count n
    let b := linearState base 3 a .destOffset m
    let u := if n = m then redirect base 4 (sitePC base 20) b
      else put (staged base 4 b) .PC (sequentialTarget base 4)
    LocalAt p base regions 2 t a ∧ LocalAt p base regions 3 a b ∧ LocalAt p base regions 4 b u ∧
      Frame p writes s u ∧ u.regs.get? .PC = some (if n = m then sitePC base 20 else sitePC base 5) ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = t.regs.get? .x2 ∧
      GPR.descriptor.get u = GPR.descriptor.get t ∧
      GPR.source.get u = GPR.source.get t ∧ GPR.dest.get u = GPR.dest.get t ∧
      GPR.count.get u = some n ∧ GPR.destOffset.get u = some m := by
  intro n m a b u
  obtain ⟨_, frameA⟩ := descriptorFetch frame access JobLoad.leftCount
    (frame.codeAt boundary valid loaded even pc) arg
  have loadLeft := descriptorLocal (frame.context boundary loaded valid even) boundary access
    JobLoad.leftCount protectedJob (access.span _ JobLoad.leftCount.member) pc arg
  have nextA : sequentialTarget base 2 = sitePC base 3 := by
    change base + 4#64 + 4#64 = base + 8#64
    rw [BitVec.add_assoc]
    rfl
  have pcA : a.regs.get? .PC = some (sitePC base 3) :=
    (linearPC base 2 t .count n).trans (congrArg some nextA)
  have argA : GPR.descriptor.get a = some job :=
    (linearOther (by decide) base 2 t n : GPR.descriptor.get a = GPR.descriptor.get t).trans arg
  have mSame : descriptorWord p a job 40 = m := rfl
  obtain ⟨_, frameB⟩ := descriptorFetch frameA access JobLoad.rightCount
    (frameA.codeAt boundary valid loaded even pcA) argA
  have loadRight := descriptorLocal (frameA.context boundary loaded valid even) boundary access
    JobLoad.rightCount protectedJob (access.span _ JobLoad.rightCount.member) pcA argA
  have nextB : sequentialTarget base 3 = sitePC base 4 := by
    change base + 8#64 + 4#64 = base + 12#64
    rw [BitVec.add_assoc]
    rfl
  have checkedRight : LocalAt p base regions 3 a b := by
    change LocalAt p base regions 3 a (linearState base 3 a .destOffset (descriptorWord p a job 40)) at loadRight
    rw [mSame] at loadRight
    exact loadRight
  have frameB' : Frame p writes s b := by
    change Frame p writes s (linearState base 3 a .destOffset (descriptorWord p a job 40)) at frameB
    rw [mSame] at frameB
    exact frameB
  have pcB : b.regs.get? .PC = some (sitePC base 4) :=
    (linearPC base 3 a .destOffset m).trans (congrArg some nextB)
  have leftB : GPR.count.get b = some n :=
    (linearOther (by decide) base 3 a m : GPR.count.get b = GPR.count.get a).trans
      (linearGet base 2 t .count n)
  have rightB : GPR.destOffset.get b = some m := linearGet base 3 a .destOffset m
  have tested := (frameB'.context boundary loaded valid even).localBranch boundary pcB
    (left := .count) (right := .destOffset) Branch.matching leftB rightB (regions := regions)
  have prepared := frameB'.stage base 4
  have unchanged (r : GPR) (fromLeft : r ≠ .count) (fromRight : r ≠ .destOffset) :
      r.get b = r.get t :=
    (linearOther fromRight base 3 a m).trans (linearOther fromLeft base 2 t n)
  have ptrB : b.regs.get? .x2 = t.regs.get? .x2 := by
    have one (i : Index) (state : Machine) (r : GPR) (value : Address)
        (other : (.x2 : Register) ≠ r.reg) :
        (linearState base i state r value).regs.get? .x2 = state.regs.get? .x2 :=
      (read_put_other _ .PC .x2 _ (by decide)).trans
        ((read_put_other _ r.reg .x2 _ other).trans (read_put_other _ .nextPC .x2 _ (by decide)))
    exact (one 3 a .destOffset m (by decide)).trans (one 2 t .count n (by decide))
  refine ⟨loadLeft, checkedRight, ?_⟩
  by_cases same : n = m
  · have taken : LocalAt p base regions 4 b (redirect base 4 (sitePC base 20) b) := by
      simpa only [testState, decide_eq_true same, if_true] using tested
    have final : Frame p writes s (redirect base 4 (sitePC base 20) b) :=
      (prepared.trans (Frame.putLocal p writes _ .nextPC rfl _)).trans
        (Frame.putLocal p writes _ .PC rfl _)
    dsimp only [u]
    rw [if_pos same, if_pos same]
    let z := redirect base 4 (sitePC base 20) b
    have sameReg (r : GPR) : r.get z = r.get b := by
      simp only [z, redirect, staged, GPR.getPC, GPR.getNext]
    have ptrZ : z.regs.get? .x2 = b.regs.get? .x2 :=
      (read_put_other _ .PC .x2 _ (by decide)).trans
        ((read_put_other _ .nextPC .x2 _ (by decide)).trans (read_put_other _ .nextPC .x2 _ (by decide)))
    exact ⟨taken, final, read_put _ _ _, rfl, ptrZ.trans ptrB,
      (sameReg _).trans (unchanged _ (by decide) (by decide)),
      (sameReg _).trans (unchanged _ (by decide) (by decide)),
      (sameReg _).trans (unchanged _ (by decide) (by decide)),
      (sameReg _).trans leftB, (sameReg _).trans rightB⟩
  · have pass : LocalAt p base regions 4 b (put (staged base 4 b) .PC (sequentialTarget base 4)) := by
      simpa only [testState, decide_eq_false same, Bool.false_eq_true, if_false] using tested
    have next : sequentialTarget base 4 = sitePC base 5 := by
      change base + 12#64 + 4#64 = base + 16#64
      rw [BitVec.add_assoc]
      rfl
    dsimp only [u]
    rw [if_neg same, if_neg same]
    let z := put (staged base 4 b) .PC (sequentialTarget base 4)
    have sameReg (r : GPR) : r.get z = r.get b := by
      simp only [z, staged, GPR.getPC, GPR.getNext]
    have ptrZ : z.regs.get? .x2 = b.regs.get? .x2 :=
      (read_put_other _ .PC .x2 _ (by decide)).trans (read_put_other _ .nextPC .x2 _ (by decide))
    exact ⟨pass, prepared.trans (Frame.putLocal p writes _ .PC rfl _),
      (read_put _ _ _).trans (congrArg some next), rfl, ptrZ.trans ptrB,
      (sameReg _).trans (unchanged _ (by decide) (by decide)),
      (sameReg _).trans (unchanged _ (by decide) (by decide)),
      (sameReg _).trans (unchanged _ (by decide) (by decide)),
      (sameReg _).trans leftB, (sameReg _).trans rightB⟩

end Libp2p.ByteComparison.RISCV64
