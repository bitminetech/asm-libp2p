import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.FieldBytesRISCV64Selection
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.FieldBytes.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 92}

theorem finishCheck (e : Boundary c p s)
    (inv : EndReady c p s t (reference c.q)) :
    ∃ u, Segment c.base c.caller t (endPath c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = (result c p s).mem := by
  have l0 : Live c p s t 88 := inv.live
  obtain ⟨old14,old15⟩ := inv.regs
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old14,old15]
  have v14at0 : t.regs.get? .x14 = some ((reference c.q).start) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old14,old15]
  have ok0 : c.writable (c.actions) := (.inl rfl)
  let m1 := storeAdvanced p c.base 88 t (c.actions) ((reference c.q).start)
  obtain ⟨edge0,l1⟩ := l0.store (j:=89) (word:=(reference c.q).start) (ptr:=c.actions) (a:=c.actions) e
    (.Regidx 14) (.Regidx 11) 0 rfl ok0 (alignWrite e ok0) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) (reg14 _ _ ((prepare_read (by decide)).trans v14at0)) rfl
  have obs0 : Recorded c (event c.base 88 (some (c.actions,8))) t m1 := by
    apply edge0.recorded
    change event c.base 88 ((t.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [v11at0]; simp
  have v11at1 : m1.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old14,old15]
  have v15at1 : m1.regs.get? .x15 = some ((reference c.q).length) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old14,old15]
  have ok1 : c.writable (c.actions+8) := (.inr rfl)
  let m2 := storeAdvanced p c.base 89 m1 (c.actions+8) ((reference c.q).length)
  obtain ⟨edge1,l2⟩ := l1.store (j:=90) (word:=(reference c.q).length) (ptr:=c.actions) (a:=c.actions+8) e
    (.Regidx 15) (.Regidx 11) 8 rfl ok1 (alignWrite e ok1) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at1)) (reg15 _ _ ((prepare_read (by decide)).trans v15at1)) rfl
  have obs1 : Recorded c (event c.base 89 (some (c.actions+8,8))) m1 m2 := by
    apply edge1.recorded
    change event c.base 89 ((m1.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [v11at1]; rfl
  have ex2 := Observed.RISCV64.execute_addi (prepared c.base 90 m2) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 90 m2) = .ok 0#64 _ from rfl) (put10 _ _)
  rw [BitVec.zero_add] at ex2
  let m3 := advanceRegister c.base 90 m2 .x10 (0#64)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=91) e .x10 (0#64) rfl (by decide) rfl ex2
  have link := (l3.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 91 m3) := l3.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 91 m3) c.caller (sequentialTarget c.base 91)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let m4 := returns c.base c.caller m3
  have edge3 : Edge c 91 m3 m4 := l3.step e ret (read_put _ _ _)
  refine ⟨m4,?_,?_⟩
  · exact obs0 (obs1 (edge2.recorded rfl (edge3.recorded rfl (.done _))))
  refine ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩
  · exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC)).trans
      ((read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans
      ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  · have h1 : m1.mem = (storeWord p s c.actions (reference c.q).start).mem :=
      storeEq (t:=t) (m:=s) inv.mem c.actions (reference c.q).start p
    have h2 := storeEq h1 (c.actions+8) (reference c.q).length p
    exact h2

end Libp2p.FieldBytes.RISCV64
