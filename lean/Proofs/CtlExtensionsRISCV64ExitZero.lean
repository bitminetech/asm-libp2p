import Proofs.GSRpcRISCV64Shifts
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlExtensionsRISCV64Selection
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlExtensions.RISCV64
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
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 95}

theorem finishExitZero {v : Word} (e : Boundary c p s)
    (inv : EndReady c p s t v) (h : v = 0) :
    ∃ u, Segment c.base c.caller t (endPath c v) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧
      u.mem = (storeWord p s (c.actions+16) (marked c.q v)).mem := by
  rw [endPath,if_pos h]
  have l0 := inv.live
  have v11at0 : t.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.io,inv.lastVal]
  have ok0 : c.readable (c.actions+16) 8 := .inl ⟨rfl,(.inr (.inr rfl))⟩
  let m1 := advanceRegister c.base 86 t .x16 (c.q.flags)
  obtain ⟨edge0,l1⟩ := l0.load (j:=87) (ptr:=c.actions) (a:=c.actions+16) (word:=c.q.flags) e
    (.Regidx 11) (.Regidx 16) 16 .x16 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((mapped_equal (w:=p.view s) 8 (fun _ _ => viewEq (t:=t) (m:=s) p inv.mem _)).trans e.flags) put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 86 (some (c.actions+16,8))) t m1 := by
    apply edge0.recorded
    change event c.base 86 ((t.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [v11at0]; rfl
  have v12at1 : m1.regs.get? .x12 = some (v) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.io,inv.lastVal]
  have ex1 := branch87 e l1 v12at1
  have dec1 : (v) = (0#64) := by exact h
  dsimp only at ex1
  rw [if_pos dec1] at ex1
  let m2 := redirect c.base 87 89 m1
  obtain ⟨edge1,l2⟩ := l1.taken (j:=89) e ex1
  have v16at2 : m2.regs.get? .x16 = some (c.q.flags) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.io,inv.lastVal]
  have ex2 := GSRpc.RISCV64.execute_ori (prepared c.base 89 m2) _ (.Regidx 16) (.Regidx 16) 32 _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at2)) (put16 _ _)
  let m3 := advanceRegister c.base 89 m2 .x16 ((c.q.flags) ||| 32#64)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=90) e .x16 ((c.q.flags) ||| 32#64) rfl (by decide) rfl ex2
  have v11at3 : m3.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.io,inv.lastVal]
  have v16at3 : m3.regs.get? .x16 = some ((c.q.flags) ||| 32#64) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.io,inv.lastVal]
  have ok3 : c.writable (c.actions+16) := rfl
  let m4 := storeAdvanced p c.base 90 m3 (c.actions+16) ((c.q.flags) ||| 32#64)
  obtain ⟨edge3,l4⟩ := l3.store (j:=91) (word:=(c.q.flags) ||| 32#64) (ptr:=c.actions) (a:=c.actions+16) e
    (.Regidx 16) (.Regidx 11) 16 rfl ok3 (alignWrite e ok3) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at3)) (reg16 _ _ ((prepare_read (by decide)).trans v16at3)) rfl
  have obs3 : Recorded c (event c.base 90 (some (c.actions+16,8))) m3 m4 := by
    apply edge3.recorded
    change event c.base 90 ((m3.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [v11at3]; rfl
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 91 m4) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 91 m4) = .ok 0#64 _ from rfl) (put10 _ _)
  rw [BitVec.zero_add] at ex4
  let m5 := advanceRegister c.base 91 m4 .x10 (0#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=92) e .x10 (0#64) rfl (by decide) rfl ex4
  have link := (l5.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 92 m5) := l5.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 92 m5) c.caller (sequentialTarget c.base 92)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let m6 := returns c.base c.caller m5
  have edge5 : Edge c 92 m5 m6 := l5.step e ret (read_put _ _ _)
  refine ⟨m6,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (edge2.recorded rfl (obs3 (edge4.recorded rfl (edge5.recorded rfl (.done _))))))
  refine ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩
  · exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC)).trans
      ((read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans
      ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  · rw [marked,if_pos h]
    have before : m3.mem = s.mem := inv.mem
    exact storeEq before (c.actions+16) _ p

end Libp2p.CtlExtensions.RISCV64
