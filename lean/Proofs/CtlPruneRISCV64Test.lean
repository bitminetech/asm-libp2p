import Proofs.CtlPruneRISCV64Scan
import Models.CtlPruneRISCV64Post
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {pos : Nat} {f : Fields}

structure Checked (c : Call) (p : Mapping) (s t : Machine) (pos : Nat) (f : Fields) : Prop extends
    At c p s t (if (answer c pos).found = 1 then c.base+104 else c.base+224) pos f where
  fresh : Inputs c.a (view p t).read64 (view p t).read8
  reply : Reply c pos (view p t)

theorem test (e : Boundary c p s) (h : Decoded c p s t pos f) :
    ∃ u, Segment c.base c.caller t (testEvents c) u ∧ Checked c p s u pos f := by
  let m23 := t
  have l23 : Live c p s m23 23 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p23_2 : m23.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok23 : c.access (c.frame+80) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))⟩)
  have value23 : loadWord p m23 (c.frame+80) = (answer c pos).found := by
    rw [readView]; exact h.reply.found
  let m24 := advanceRegister c.base 23 m23 .x14 ((answer c pos).found)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=c.frame) (a:=c.frame+80) (word:=(answer c pos).found) e
    (.Regidx 2) (.Regidx 14) 80 .x14 id rfl ok23 (e.readAligned _ _ ok23) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p23_2)) value23 put14 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (c.frame+80,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p23_2]; rfl
  have ex24 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 24 m24) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 1
    rfl (put15 _ _)
  let m25 := advanceRegister c.base 24 m24 .x15 (1)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x15 (1) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have lhs : m25.regs.get? .x14 = some (answer c pos).found := by
    simp (disch := decide) only [m25,m24,advance_known,advance_other]
  have rhs : m25.regs.get? .x15 = some 1 := advance_known _ _ _ _ _ (by decide)
  have run := (stepBranch (j:=56) (k:=26) e l25 124 (.Regidx 14) (.Regidx 15)
    .BNE (answer c pos).found 1 rfl rfl rfl
    (reg14 _ _ ((prepare_read (by decide)).trans lhs)) (reg15 _ _ ((prepare_read (by decide)).trans rhs))).1
  by_cases ok : (answer c pos).found = 1
  · rw [if_neg (show ¬ BehaviourPenalty.RISCV64.branchTaken .BNE (answer c pos).found 1 = true by rw [ok]; decide)] at run
    obtain ⟨edge,live⟩ := l25.fall (j:=26) e rfl run
    refine ⟨_,r23 (r24 (edge.recorded (data:=none) rfl (.done _))),
      ⟨⟨⟨live.stable,h.frame,h.saved⟩,?_,?_⟩,h.fresh,h.reply⟩⟩
    · rw [if_pos ok]; exact live.pc
    · simp (disch := decide) only [proceeded,m25,m24,m23,advance_other,h.stack]
  · rw [if_pos (show BehaviourPenalty.RISCV64.branchTaken .BNE (answer c pos).found 1 = true by exact bne_iff_ne.mpr ok)] at run
    obtain ⟨edge,live⟩ := l25.taken (j:=56) e run
    refine ⟨_,r23 (r24 (edge.recorded (data:=none) rfl (.done _))),
      ⟨⟨⟨live.stable,h.frame,h.saved⟩,?_,?_⟩,h.fresh,h.reply⟩⟩
    · rw [if_neg ok]; exact live.pc
    · simp (disch := decide) only [redirected,m25,m24,m23,advance_other,h.stack]

end Libp2p.CtlPrune.RISCV64
