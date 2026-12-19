import Proofs.ScoreMeshLeaveRISCV64Delta
import Proofs.BehaviourPenaltyRISCV64Boundary
noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64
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


theorem accrue (e : Boundary c p s) {i j : Fin 159} (l : Live c p s t i)
    (bits : Word) (src : t.regs.get? .x12 = some bits)
    (shape : (siteAt i).scalar = .CSRReg (1,.Regidx 12,.Regidx 0,.CSRRS))
    (fall : sequentialTarget 0 i = sitePC 0 j) :
    ∃ u, Recorded c (event c.base i) t u ∧ Live c p s u j ∧ u.mem = t.mem ∧
      controls u = raised (controls t) (bits.setWidth 5) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .fcsr → r ≠ .mstatus → u.regs.get? r = t.regs.get? r) := by
  let w := prepared c.base i t
  have st : Stable p s w := l.stable.put .nextPC _ rfl
  have profile := e.floatProfile _ st
  obtain ⟨fc,initial⟩ := profile.control
  obtain ⟨isa,status,isaVal,ms,ext,en⟩ := profile.float
  have arg : w.regs.get? .x12 = some bits := (prepare_read (by decide : Register.x12 ≠ .nextPC)).trans src
  have eff := BehaviourPenalty.RISCV64.actual_fflags w bits fc isa status initial ms profile.user isaVal ext en
    profile.noZfinx (reg12 _ _ arg)
  let accrued := _get_Fcsr_FFLAGS fc ||| bits.setWidth 5
  let z := withFflags w fc status accrued
  let u := put z .PC (sequentialTarget c.base i)
  have next : z.regs.get? .nextPC = some (sequentialTarget c.base i) := by
    simp (disch := decide) only [z,csrOther,read_put_other,w,prepared,read_put]
  have edge : Edge c i t u := l.step e (by rw [shape];exact eff) next
  have live : Live c p s u j := ⟨(st.flags fc status accrued initial ms).put .PC _ rfl,l.loaded,
    (read_put _ _ _).trans (congrArg some (pc_next _ _ _ fall))⟩
  have orig : controls w = controls t := by
    simp (disch := decide) only [controls,w,prepared,read_put_other]
  have final := BehaviourPenalty.RISCV64.fflags_registers w fc status accrued
  refine ⟨u,edge.recorded (by unfold observe;rw [shape];rfl),live,rfl,?_,?_⟩
  · rw [← orig,controls,controls,initial,ms]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact Prod.ext final.1 final.2
  · intro r h k a b
    rw [read_put_other _ _ _ _ h,csrOther _ _ _ _ _ a b]
    exact prepare_read k

end Libp2p.ScoreMeshLeave.RISCV64
