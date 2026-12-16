import Proofs.ScoreDeliveryRISCV64Reload
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem Stable.flags {p : Placement} {initial s : Machine} (stable : Stable p initial s)
    (control : BitVec 32) (status : BitVec 64) (flags : BitVec 5)
    (fc : s.regs.get? .fcsr = some control) (ms : s.regs.get? .mstatus = some status) :
    Stable p initial (Libp2p.RISCV64.FFlags.withFflags s control status flags) := by
  let rounding := Sail.BitVec.updateSubrange control 7 5 (_get_Fcsr_FRM control)
  let sticky := Sail.BitVec.updateSubrange rounding 4 0 flags
  let dirty := Sail.BitVec.updateSubrange status 14 13 3#2
  let sd := Sail.BitVec.updateSubrange dirty 63 63 1#1
  let result := Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put
    (Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put s .fcsr rounding) .fcsr sticky)
      .mstatus dirty) .mstatus sd
  change Stable p initial result
  refine ⟨?_,stable.tags,stable.effects,stable.cycles,stable.choices,stable.ordinary,?_,?_⟩
  · intro q hq a b
    unfold result
    rw [read_put_other _ _ _ _ b, read_put_other _ _ _ _ b,
      read_put_other _ _ _ _ a, read_put_other _ _ _ _ a]
    exact stable.registers q hq a b
  · have prior := stable.control
    rw [fc, ms] at prior
    unfold result
    have other : Register.fcsr ≠ .mstatus := by decide
    simp only [read_put_other _ _ _ _ other, read_put]
    exact .flags prior flags

  · intro init
    unfold result
    repeat' apply ScoreInvalid.RISCV64.Initialized.afterPut
    exact stable.initialized init

variable {m : Machine} {a cap mask old x : Word} {f : Controls}

open Libp2p.RISCV64.FFlags (withFflags)

theorem csrOther (s : Machine) (ctl : BitVec 32) (status : Word) (bits : BitVec 5)
    (r : Register) (a : r ≠ .fcsr) (b : r ≠ .mstatus) :
    (withFflags s ctl status bits).regs.get? r = s.regs.get? r := by
  let rounding := Sail.BitVec.updateSubrange ctl 7 5 (_get_Fcsr_FRM ctl)
  let sticky := Sail.BitVec.updateSubrange rounding 4 0 bits
  let dirty := Sail.BitVec.updateSubrange status 14 13 3#2
  let sd := Sail.BitVec.updateSubrange dirty 63 63 1#1
  change (put (put (put (put s .fcsr rounding) .fcsr sticky) .mstatus dirty) .mstatus sd).regs.get? r = _
  rw [read_put_other _ _ _ _ b,read_put_other _ _ _ _ b,read_put_other _ _ _ _ a,read_put_other _ _ _ _ a]

theorem invalid (e : Boundary c p s) (h : StateAt c p s t 62 m f mask)
    (addr : t.regs.get? .x10 = some a) :
    ∃ u, Segment c.base c.caller t [event c.base 62,event c.base 63] u ∧
      StateAt c p s u 64 m (raised f 16) mask ∧ u.regs.get? .x10 = some a := by
  obtain ⟨l62,sp,mem,ctl,slots⟩ := h
  let m62 := t
  let m63 := advanceRegister c.base 62 m62 .x12 (16#64)
  have ex62 := Observed.RISCV64.execute_addi (prepared c.base 62 m62)
    _ (.Regidx 0) (.Regidx 12) (16) (0)
    rfl (put12 _ _)
  obtain ⟨h62,l63⟩ := l62.writeReg (j:=63) e .x12 (16#64) rfl (by decide) rfl ex62
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl

  let w := prepared c.base 63 m63
  have st : Stable p s w := l63.stable.put .nextPC _ rfl
  have profile := e.floatProfile _ st
  obtain ⟨fc,initial⟩ := profile.control
  obtain ⟨isa,status,isaVal,ms,ext,en⟩ := profile.float
  have src : w.regs.get? .x12 = some 16#64 := by
    rw [show w = prepared c.base 63 m63 by rfl,prepare_read (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have eff := BehaviourPenalty.RISCV64.actual_fflags w 16#64 fc isa status initial ms profile.user isaVal ext en
    profile.noZfinx (reg12 _ _ src)
  let bits := _get_Fcsr_FFLAGS fc ||| 16#5
  let z := withFflags w fc status bits
  let u := put z .PC (sequentialTarget c.base 63)
  have next : z.regs.get? .nextPC = some (sequentialTarget c.base 63) := by
    simp (disch := decide) only [z,csrOther,read_put_other,w,prepared,read_put]
  have edge : Edge c 63 m63 u := l63.step e eff next
  have r63 : Recorded c (event c.base 63) m63 u := edge.recorded rfl
  have live : Live c p s u 64 := ⟨(st.flags fc status bits initial ms).put .PC _ rfl,l63.loaded,
    (read_put _ _ _).trans (congrArg some (pc_next _ 63 64 rfl))⟩
  have orig : controls w = f := by
    simp (disch := decide) only [controls,w,prepared,m63,m62,read_put_other,advance_other]
    exact ctl
  have final := BehaviourPenalty.RISCV64.fflags_registers w fc status bits
  refine ⟨u,r62 (r63 (.done _)),⟨live,?_,mem.same rfl,?_,slots.same rfl⟩,?_⟩
  · simp (disch := decide) only [u,z,csrOther,w,prepared,m63,m62,read_put_other,advance_other,sp]
  · rw [← orig,controls,controls,initial,ms]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact Prod.ext final.1 final.2
  · simp (disch := decide) only [u,z,csrOther,w,prepared,m63,m62,read_put_other,advance_other,addr]

end Libp2p.ScoreDelivery.RISCV64
