import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.MsTakeRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.MsTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 1750000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 56}

theorem finishCheck (e : Boundary c p s)
    (inv : Inv c p s t (reference c.q).taken (.report (reference c.q).width (reference c.q).outcome)) :
    ∃ u, Segment c.base c.caller t (endPath c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = (result c p s).mem := by
  have l0 : Live c p s t 52 := inv.live
  have r31 : t.regs.get? .x31 = some (reference c.q).outcome.code := inv.regs
  have v12at0 : t.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r12,inv.r13,r31]
  have v13at0 : t.regs.get? .x13 = some (word (reference c.q).taken) := by
    simp (disch := decide) only [advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r12,inv.r13,r31]
  have ok0 : c.writable (c.actions+24) := (.inr (.inr (.inl rfl)))
  let m1 := storeAdvanced p c.base 52 t (c.actions+24) (word (reference c.q).taken)
  obtain ⟨h0,l1⟩ := l0.store (j:=53) (word:=word (reference c.q).taken) (ptr:=c.actions) (a:=c.actions+24) e
    (.Regidx 13) (.Regidx 12) 24 rfl ok0 (alignWrite e ok0) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at0)) (reg13 _ _ ((prepare_read (by decide)).trans v13at0)) rfl
  have obs0 : Recorded c (event c.base 52 (some (c.actions+24,8))) t m1 := by
    apply h0.recorded
    change event c.base 52 ((t.regs.get? .x12).map (fun y => (y + (24#64),8))) = _
    rw [v12at0]; rfl
  have v12at1 : m1.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r12,inv.r13,r31]
  have v31at1 : m1.regs.get? .x31 = some ((reference c.q).outcome.code) := by
    simp (disch := decide) only [m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r12,inv.r13,r31]
  have ok1 : c.writable (c.actions+32) := (.inr (.inr (.inr rfl)))
  let m2 := storeAdvanced p c.base 53 m1 (c.actions+32) ((reference c.q).outcome.code)
  obtain ⟨h1,l2⟩ := l1.store (j:=54) (word:=(reference c.q).outcome.code) (ptr:=c.actions) (a:=c.actions+32) e
    (.Regidx 31) (.Regidx 12) 32 rfl ok1 (alignWrite e ok1) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at1)) (reg31 _ _ ((prepare_read (by decide)).trans v31at1)) rfl
  have obs1 : Recorded c (event c.base 53 (some (c.actions+32,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 53 ((m1.regs.get? .x12).map (fun y => (y + (32#64),8))) = _
    rw [v12at1]; rfl
  have ex2 := Observed.RISCV64.execute_addi (prepared c.base 54 m2) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 54 m2) = .ok 0#64 _ from rfl) (put10 _ _)
  rw [BitVec.zero_add] at ex2
  let m3 := advanceRegister c.base 54 m2 .x10 (0#64)
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=55) e .x10 (0#64) rfl (by decide) rfl ex2
  have link := (l3.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 55 m3) := l3.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 55 m3) c.caller (sequentialTarget c.base 55)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let m4 := returns c.base c.caller m3
  have h3 : Edge c 55 m3 m4 := l3.step e ret (read_put _ _ _)
  refine ⟨m4,?_,?_⟩
  · exact obs0 (obs1 (h2.recorded rfl (h3.recorded rfl (.done _))))
  refine ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩
  · exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC)).trans
      ((read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans
      ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  · exact storeEq (storeEq inv.mem _ _ p) _ _ p

end Libp2p.MsTake.RISCV64
