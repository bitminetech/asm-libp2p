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

theorem beginCheck (e : Boundary c p s) (fresh : ¬repeated c.q) :
    ∃ u, Segment c.base c.caller s (startPath c) u ∧ Inv 0 c p s u 0 .initial := by
  obtain ⟨off,count,_⟩ := e.inputs
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have v11at0 : s.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have ok0 : c.readable (c.actions+16) 8 := .inl ⟨rfl,(.inr (.inr rfl))⟩
  let m1 := advanceRegister c.base 0 s .x12 (c.q.flags)
  obtain ⟨edge0,l1⟩ := l0.load (j:=1) (ptr:=c.actions) (a:=c.actions+16) (word:=c.q.flags) e
    (.Regidx 11) (.Regidx 12) 16 .x12 (fun w => w) rfl ok0 (alignRead e ok0) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) e.flags put12 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 0 (some (c.actions+16,8))) s m1 := by
    apply edge0.recorded
    change event c.base 0 ((s.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [v11at0]; rfl
  have v12at1 : m1.regs.get? .x12 = some (c.q.flags) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have ex1 := ShellSize.RISCV64.execute_andi (prepared c.base 1 m1) _ (.Regidx 12) (.Regidx 12) 48 _
    (reg12 _ _ ((prepare_read (by decide)).trans v12at1)) (put12 _ _)
  let m2 := advanceRegister c.base 1 m1 .x12 ((c.q.flags) &&& 48#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=2) e .x12 ((c.q.flags) &&& 48#64) rfl (by decide) rfl ex1
  have v12at2 : m2.regs.get? .x12 = some ((c.q.flags) &&& 48#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have ex2 := branch2 e l2 v12at2
  have dec2 : ¬(((c.q.flags) &&& 48#64) ≠ (0#64)) := by exact fresh
  dsimp only at ex2
  rw [if_neg dec2] at ex2
  let m3 := proceed c.base 2 m2
  obtain ⟨edge2,l3⟩ := l2.fall (j:=3) e rfl ex2
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 3 m3) _ (.Regidx 0) (.Regidx 12) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 3 m3) = .ok 0#64 _ from rfl) (put12 _ _)
  rw [BitVec.zero_add] at ex3
  let m4 := advanceRegister c.base 3 m3 .x12 (0#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=4) e .x12 (0#64) rfl (by decide) rfl ex3
  have v11at4 : m4.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have ok4 : c.readable (c.actions) 8 := .inl ⟨rfl,(.inl rfl)⟩
  let m5 := advanceRegister c.base 4 m4 .x16 (word c.q.offset)
  obtain ⟨edge4,l5⟩ := l4.load (j:=5) (ptr:=c.actions) (a:=c.actions) (word:=word c.q.offset) e
    (.Regidx 11) (.Regidx 16) 0 .x16 (fun w => w) rfl ok4 (alignRead e ok4) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans v11at4)) off put16 rfl (by decide) rfl
  have obs4 : Recorded c (event c.base 4 (some (c.actions,8))) m4 m5 := by
    apply edge4.recorded
    change event c.base 4 ((m4.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [v11at4]; simp
  have v10at5 : m5.regs.get? .x10 = some (c.request) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have v16at5 : m5.regs.get? .x16 = some (word c.q.offset) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have ex5 := Observed.RISCV64.execute_add (prepared c.base 5 m5) _ (.Regidx 16) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at5)) (reg16 _ _ ((prepare_read (by decide)).trans v16at5)) (put10 _ _)
  let m6 := advanceRegister c.base 5 m5 .x10 ((c.request) + (word c.q.offset))
  obtain ⟨edge5,l6⟩ := l5.writeReg (j:=6) e .x10 ((c.request) + (word c.q.offset)) rfl (by decide) rfl ex5
  have v11at6 : m6.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have ok6 : c.readable (c.actions+8) 8 := .inl ⟨rfl,(.inr (.inl rfl))⟩
  let m7 := advanceRegister c.base 6 m6 .x28 (word c.q.input.length)
  obtain ⟨edge6,l7⟩ := l6.load (j:=7) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.input.length) e
    (.Regidx 11) (.Regidx 28) 8 .x28 (fun w => w) rfl ok6 (alignRead e ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at6)) count put28 rfl (by decide) rfl
  have obs6 : Recorded c (event c.base 6 (some (c.actions+8,8))) m6 m7 := by
    apply edge6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [v11at6]; rfl
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 7 m7) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 7 m7) = .ok 0#64 _ from rfl) (put13 _ _)
  rw [BitVec.zero_add] at ex7
  let m8 := advanceRegister c.base 7 m7 .x13 (0#64)
  obtain ⟨edge7,l8⟩ := l7.writeReg (j:=8) e .x13 (0#64) rfl (by decide) rfl ex7
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _ (.Regidx 0) (.Regidx 29) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 8 m8) = .ok 0#64 _ from rfl) (put29 _ _)
  rw [BitVec.zero_add] at ex8
  let m9 := advanceRegister c.base 8 m8 .x29 (0#64)
  obtain ⟨edge8,l9⟩ := l8.writeReg (j:=9) e .x29 (0#64) rfl (by decide) rfl ex8
  refine ⟨m9,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (obs4 (edge5.recorded rfl (obs6 (edge7.recorded rfl (edge8.recorded rfl (.done _)))))))))
  refine ⟨l9,?_,?_,?_,?_,?_⟩
  · rfl
  all_goals simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr,atStage,source,word,BitVec.ofNat_toNat,BitVec.add_zero]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.CtlExtensions.RISCV64
