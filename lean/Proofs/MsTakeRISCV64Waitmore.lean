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

theorem simWaitmore {j : Nat} {k : Nat} {v : Word} (e : Boundary c p s) (_h : Fits c.q j)
    (inv : Inv c p s t j (.check k v)) (nz : v ≠ 0) (room : ¬word c.q.capacity - word k < v) (short : word (size c.q j) < v + word k) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.waitMore,j,0⟩) u ∧ Inv c p s u j (.outer) := by
  have l0 : Live c p s t 38 := inv.live
  have mem : t.mem = (data c p s j).mem := inv.mem
  obtain ⟨r5,r7⟩ := inv.regs
  have v7at0 : t.regs.get? .x7 = some (v) := by
    simp (disch := decide) only [advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r7]
  have ex0 := branch38 e l0 v7at0
  have dec0 : ¬((v) = (0#64)) := by exact nz
  dsimp only at ex0
  rw [if_neg dec0] at ex0
  let m1 := proceed c.base 38 t
  obtain ⟨h0,l1⟩ := l0.fall (j:=39) e rfl ex0
  have v16at1 : m1.regs.get? .x16 = some (word c.q.capacity) := by
    simp (disch := decide) only [m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r7]
  have v5at1 : m1.regs.get? .x5 = some (word k) := by
    simp (disch := decide) only [m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r7]
  have ex1 := Observed.RISCV64.execute_sub (prepared c.base 39 m1) _ (.Regidx 5) (.Regidx 16) (.Regidx 28) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at1)) (reg5 _ _ ((prepare_read (by decide)).trans v5at1)) (put28 _ _)
  let m2 := advanceRegister c.base 39 m1 .x28 ((word c.q.capacity) - (word k))
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=40) e .x28 ((word c.q.capacity) - (word k)) rfl (by decide) rfl ex1
  have v28at2 : m2.regs.get? .x28 = some ((word c.q.capacity) - (word k)) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r7]
  have v7at2 : m2.regs.get? .x7 = some (v) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r7]
  have ex2 := branch40 e l2 v28at2 v7at2
  have dec2 : ¬(((word c.q.capacity) - (word k)) < (v)) := by exact room
  dsimp only at ex2
  rw [if_neg dec2] at ex2
  let m3 := proceed c.base 40 m2
  obtain ⟨h2,l3⟩ := l2.fall (j:=41) e rfl ex2
  have v7at3 : m3.regs.get? .x7 = some (v) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r7]
  have v5at3 : m3.regs.get? .x5 = some (word k) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r7]
  have ex3 := Observed.RISCV64.execute_add (prepared c.base 41 m3) _ (.Regidx 5) (.Regidx 7) (.Regidx 28) _ _
    (reg7 _ _ ((prepare_read (by decide)).trans v7at3)) (reg5 _ _ ((prepare_read (by decide)).trans v5at3)) (put28 _ _)
  let m4 := advanceRegister c.base 41 m3 .x28 ((v) + (word k))
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=42) e .x28 ((v) + (word k)) rfl (by decide) rfl ex3
  have v14at4 : m4.regs.get? .x14 = some (word (size c.q j)) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r7]
  have v28at4 : m4.regs.get? .x28 = some ((v) + (word k)) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r7]
  have ex4 := branch42 e l4 v14at4 v28at4
  have dec4 : (word (size c.q j)) < ((v) + (word k)) := by exact short
  dsimp only at ex4
  rw [if_pos dec4] at ex4
  let m5 := redirect c.base 42 8 m4
  obtain ⟨h4,l5⟩ := l4.taken (j:=8) e ex4
  refine ⟨m5,?_,?_⟩
  · exact h0.recorded rfl (h1.recorded rfl (h2.recorded rfl (h3.recorded rfl (h4.recorded rfl (.done _)))))
  refine ⟨l5,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r7,atStage,Outcome.code]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.MsTake.RISCV64
