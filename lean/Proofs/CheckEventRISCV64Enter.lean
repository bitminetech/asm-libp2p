import Models.CheckEventRISCV64Frame
import Proofs.CheckEventRISCV64View
import Proofs.CheckEventRISCV64Keys

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

def Frame (c : Call) (p : Mapping) (_s t : Machine) :=
  loadWord p t (c.frame+8) = c.caller

theorem enter (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (setupEvents c) t ∧ AtGate c p s t t .g0 ∧ Frame c p s t := by
  have entry : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero,e.pc]
  have l : Live c p s s 0 := ⟨Stable.refl p s,e.image,entry⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-16#12) input
  have adjust : c.stack + (-16#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg];rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨h,l1⟩ := l.writeReg (j:=1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := h.recorded rfl
  have sp : m1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have link : m1.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m1,advance_other,e.returnPtr]
  have u1 : Untouched c.a (view p s) (view p m1) := fun _ _ => rfl
  have f1 : Same c p s m1 := fun _ _ _ => rfl
  have arg10 : m1.regs.get? .x10 = some c.a.input := by
    simp (disch := decide) only [m1,advance_other,e.input]
  have arg11 : m1.regs.get? .x11 = some c.a.bound := by
    simp (disch := decide) only [m1,advance_other,e.bound]
  have arg12 : m1.regs.get? .x12 = some c.a.state := by
    simp (disch := decide) only [m1,advance_other,e.state]
  have p1_2 : m1.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12]
  have p1_1 : m1.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [m1,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12]
  have ok1 : c.writable (c.frame+8) := rfl
  let m2 := storeAdvanced p c.base 1 m1 (c.frame+8) (c.caller)
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 1) (.Regidx 2) 8 rfl ok1 (e.writeAligned _ ok1) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p1_2)) (read_x1 _ _ ((prepare_read (by decide)).trans p1_1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame+8,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p1_2]; rfl

  have same : Same c p s m2 := Same.store e f1 ok1 _
  refine ⟨m2,r0 (r1 (.done _)),⟨⟨l2.stable,?_,rfl,l2.loaded,preserve e same,same⟩,l2.pc,?_⟩,?_⟩
  · simp (disch := decide) only [m2,store_other,sp]
  · simp (disch := decide) only [regs0,m2,store_other,arg10,arg11,arg12,and_self,eq_self_iff_true]
  · change loadWord p (storeWord p m1 (c.frame+8) c.caller) (c.frame+8) = c.caller
    rw [readView,writeView e,RandomBlock.store_load]

end Libp2p.CheckEvent.RISCV64
