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

theorem Initialized.afterPut {m : Machine} (h : Initialized m) (r : Register)
    (v : RegisterType r) : Initialized (put m r v) := by
  intro i
  by_cases same : (BehaviourPenalty.RISCV64.physicalReg i.toNat).1 = r
  · subst r
    exact ⟨v,read_put _ _ _⟩
  · rw [read_put_other _ _ _ _ same]
    exact h i

theorem penalty (e : Boundary c p s) (dup : repeated c.q) :
    ∃ u, Segment c.base c.caller s (penaltyPath c) u ∧ Ready c p s u := by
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
  have dec2 : ((c.q.flags) &&& 48#64) ≠ (0#64) := by exact dup
  dsimp only at ex2
  rw [if_pos dec2] at ex2
  let m3 := redirect c.base 2 93 m2
  obtain ⟨edge2,l3⟩ := l2.taken (j:=93) e ex2
  have v11at3 : m3.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 93 m3) _ (.Regidx 11) (.Regidx 10) 32 _
    (reg11 _ _ ((prepare_read (by decide)).trans v11at3)) (put10 _ _)
  let m4 := advanceRegister c.base 93 m3 .x10 ((c.actions) + 32#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=94) e .x10 ((c.actions) + 32#64) rfl (by decide) rfl ex3
  have v11at4 : m4.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr]
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 94 m4) _ (.Regidx 11) (.Regidx 11) 24 _
    (reg11 _ _ ((prepare_read (by decide)).trans v11at4)) (put11 _ _)
  let m5 := advanceRegister c.base 94 m4 .x11 ((c.actions) + 24#64)
  have edge4 : Edge c 94 m4 m5 := by
    apply l4.step e ex4
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  have stable := advance_stable l4.stable c.base 94 .x11 (c.actions+24) rfl
  have after : m5.regs.get? .PC = some (c.base+380) := by
    change (put _ .PC (sequentialTarget c.base 94)).regs.get? .PC = _
    rw [read_put]
    change some (c.base + 376#64 + 4#64) = _
    rw [BitVec.add_assoc]; rfl
  refine ⟨m5,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (.done _)))))
  have init : Initialized m5 := by
    unfold m5 m4 m3 m2 m1
    simp only [advanceRegister,prepared,redirect]
    repeat' apply Initialized.afterPut
    exact e.gprs
  refine ⟨stable,rfl,after,?_,?_,init⟩
  all_goals simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.requestPtr,e.actionPtr] <;> rfl

end Libp2p.CtlExtensions.RISCV64
