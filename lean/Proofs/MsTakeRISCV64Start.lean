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

theorem beginCheck (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (startPath c) u ∧ Inv c p s u 0 .outer := by
  obtain ⟨len,cap,off,count,_⟩ := e.inputs
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have v12at0 : s.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,byte_other,store_other,redirected,proceeded,e.statePtr,e.requestPtr,e.actionPtr]
  have ok0 : c.readable (c.actions+8) 8 := .inl ⟨rfl,(.inl rfl)⟩
  let m1 := advanceRegister c.base 0 s .x13 (word c.q.offset)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.offset) e
    (.Regidx 12) (.Regidx 13) 8 .x13 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at0)) off put13 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 0 (some (c.actions+8,8))) s m1 := by
    apply h0.recorded
    change event c.base 0 ((s.regs.get? .x12).map (fun y => (y + (8#64),8))) = _
    rw [v12at0]; rfl
  have v11at1 : m1.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,e.statePtr,e.requestPtr,e.actionPtr]
  have v13at1 : m1.regs.get? .x13 = some (word c.q.offset) := by
    simp (disch := decide) only [m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,e.statePtr,e.requestPtr,e.actionPtr]
  have ex1 := Observed.RISCV64.execute_add (prepared c.base 1 m1) _ (.Regidx 13) (.Regidx 11) (.Regidx 11) _ _
    (reg11 _ _ ((prepare_read (by decide)).trans v11at1)) (reg13 _ _ ((prepare_read (by decide)).trans v13at1)) (put11 _ _)
  let m2 := advanceRegister c.base 1 m1 .x11 ((c.request) + (word c.q.offset))
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x11 ((c.request) + (word c.q.offset)) rfl (by decide) rfl ex1
  have v12at2 : m2.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,e.statePtr,e.requestPtr,e.actionPtr]
  have ok2 : c.readable (c.actions+16) 8 := .inl ⟨rfl,(.inr (.inl rfl))⟩
  let m3 := advanceRegister c.base 2 m2 .x15 (word c.q.incoming.length)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.actions) (a:=c.actions+16) (word:=word c.q.incoming.length) e
    (.Regidx 12) (.Regidx 15) 16 .x15 (fun w => w) rfl ok2 (alignRead e ok2) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at2)) count put15 rfl (by decide) rfl
  have obs2 : Recorded c (event c.base 2 (some (c.actions+16,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x12).map (fun y => (y + (16#64),8))) = _
    rw [v12at2]; rfl
  have v12at3 : m3.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,e.statePtr,e.requestPtr,e.actionPtr]
  have ok3 : c.readable (c.actions) 8 := .inl ⟨rfl,(.inr (.inr (.inl rfl)))⟩
  let m4 := advanceRegister c.base 3 m3 .x16 (word c.q.capacity)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.actions) (a:=c.actions) (word:=word c.q.capacity) e
    (.Regidx 12) (.Regidx 16) 0 .x16 (fun w => w) rfl ok3 (alignRead e ok3) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans v12at3)) cap put16 rfl (by decide) rfl
  have obs3 : Recorded c (event c.base 3 (some (c.actions,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [v12at3]; simp
  have v10at4 : m4.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,e.statePtr,e.requestPtr,e.actionPtr]
  have ok4 : c.readable (c.state+8) 8 := .inl ⟨rfl,(.inr (.inr (.inr rfl)))⟩
  let m5 := advanceRegister c.base 4 m4 .x14 (word c.q.held.length)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.state) (a:=c.state+8) (word:=word c.q.held.length) e
    (.Regidx 10) (.Regidx 14) 8 .x14 (fun w => w) rfl ok4 (alignRead e ok4) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans v10at4)) len put14 rfl (by decide) rfl
  have obs4 : Recorded c (event c.base 4 (some (c.state+8,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x10).map (fun y => (y + (8#64),8))) = _
    rw [v10at4]; rfl
  have v10at5 : m5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,e.statePtr,e.requestPtr,e.actionPtr]
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 5 m5) _ (.Regidx 10) (.Regidx 17) 24 _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at5)) (put17 _ _)
  let m6 := advanceRegister c.base 5 m5 .x17 ((c.state) + 24#64)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x17 ((c.state) + 24#64) rfl (by decide) rfl ex5
  have ex6 := Observed.RISCV64.execute_addi (prepared c.base 6 m6) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 6 m6) = .ok 0#64 _ from rfl) (put13 _ _)
  rw [BitVec.zero_add] at ex6
  let m7 := advanceRegister c.base 6 m6 .x13 (0#64)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x13 (0#64) rfl (by decide) rfl ex6
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 7 m7) _ (.Regidx 0) (.Regidx 29) 10 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 7 m7) = .ok 0#64 _ from rfl) (put29 _ _)
  rw [BitVec.zero_add] at ex7
  let m8 := advanceRegister c.base 7 m7 .x29 (10#64)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x29 (10#64) rfl (by decide) rfl ex7
  refine ⟨m8,?_,?_⟩
  · exact obs0 (h1.recorded rfl (obs2 (obs3 (obs4 (h5.recorded rfl (h6.recorded rfl (h7.recorded rfl (.done _))))))))
  refine ⟨l8,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  all_goals simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,e.statePtr,e.requestPtr,e.actionPtr,atStage,Outcome.code,size,source,buffer,Nat.add_zero]
  all_goals try rfl

end Libp2p.MsTake.RISCV64
