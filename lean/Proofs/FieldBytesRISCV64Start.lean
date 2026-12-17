import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.FieldBytesRISCV64Invariant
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

theorem beginCheck (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (startPath c) u ∧ Inv c p s u 0 .initial := by
  obtain ⟨off,count,_⟩ := e.inputs
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have v11at0 : s.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have ok0 : c.readable (c.actions) 8 := .inl ⟨rfl,(.inl rfl)⟩
  let m1 := advanceRegister c.base 0 s .x16 (word c.q.offset)
  obtain ⟨edge0,l1⟩ := l0.load (j:=1) (ptr:=c.actions) (a:=c.actions) (word:=word c.q.offset) e
    (.Regidx 11) (.Regidx 16) 0 .x16 (fun w => w) rfl ok0 (alignRead e ok0) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) off put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 0 (some (c.actions,8))) s m1 := by
    apply edge0.recorded
    change event c.base 0 ((s.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [v11at0]; simp
  have v10at1 : m1.regs.get? .x10 = some (c.request) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have v16at1 : m1.regs.get? .x16 = some (word c.q.offset) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have ex1 := Observed.RISCV64.execute_add (prepared c.base 1 m1) _ (.Regidx 16) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at1)) (reg16 _ _ ((prepare_read (by decide)).trans v16at1)) (put10 _ _)
  let m2 := advanceRegister c.base 1 m1 .x10 ((c.request) + (word c.q.offset))
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=2) e .x10 ((c.request) + (word c.q.offset)) rfl (by decide) rfl ex1
  have v11at2 : m2.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have ok2 : c.readable (c.actions+8) 8 := .inl ⟨rfl,(.inr (.inl rfl))⟩
  let m3 := advanceRegister c.base 2 m2 .x28 (word c.q.input.length)
  obtain ⟨edge2,l3⟩ := l2.load (j:=3) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.input.length) e
    (.Regidx 11) (.Regidx 28) 8 .x28 (fun w => w) rfl ok2 (alignRead e ok2) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at2)) count put28 rfl (by decide) rfl
  have obs2 : Recorded c (event c.base 2 (some (c.actions+8,8))) m2 m3 := by
    apply edge2.recorded
    change event c.base 2 ((m2.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [v11at2]; rfl
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 3 m3) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 3 m3) = .ok 0#64 _ from rfl) (put13 _ _)
  rw [BitVec.zero_add] at ex3
  let m4 := advanceRegister c.base 3 m3 .x13 (0#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=4) e .x13 (0#64) rfl (by decide) rfl ex3
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 4 m4) _ (.Regidx 0) (.Regidx 29) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 4 m4) = .ok 0#64 _ from rfl) (put29 _ _)
  rw [BitVec.zero_add] at ex4
  let m5 := advanceRegister c.base 4 m4 .x29 (0#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=5) e .x29 (0#64) rfl (by decide) rfl ex4
  refine ⟨m5,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (obs2 (edge3.recorded rfl (edge4.recorded rfl (.done _)))))
  refine ⟨l5,?_,?_,?_,?_⟩
  · rfl
  all_goals simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr,atStage,source,scalarResult,empty,invalid,BitVec.add_zero,BitVec.zero_add,addByte,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.FieldBytes.RISCV64
