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

theorem simShort {j : Nat} {k : Nat} {a : Word} (e : Boundary c p s) (h : Fits c.q j)
    (inv : Inv c p s t j (.scan k a)) (bound : k ≤ 9) (done : ¬k < size c.q j) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.short,j,k⟩) u ∧ Inv c p s u j (.outer) := by
  have l0 : Live c p s t 20 := inv.live
  have mem : t.mem = (data c p s j).mem := inv.mem
  obtain ⟨r5,r6,r7⟩ := inv.regs
  have sl := smallSize e.valid h
  have insideEq : word k < word (size c.q j) ↔ k < size c.q j := by
    simp [word,BitVec.lt_def,Nat.mod_eq_of_lt (show size c.q j < 2^64 by omega),Nat.mod_eq_of_lt (show k < 2^64 by omega)]
  have v5at0 : t.regs.get? .x5 = some (word k) := by
    simp (disch := decide) only [advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have v14at0 : t.regs.get? .x14 = some (word (size c.q j)) := by
    simp (disch := decide) only [advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ex0 := branch20 e l0 v5at0 v14at0
  have dec0 : ¬(word k) < (word (size c.q j)) := by rw [insideEq]; exact done
  dsimp only at ex0
  rw [if_pos dec0] at ex0
  let m1 := redirect c.base 20 8 t
  obtain ⟨h0,l1⟩ := l0.taken (j:=8) e ex0
  refine ⟨m1,?_,?_⟩
  · exact h0.recorded rfl (.done _)
  refine ⟨l1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7,atStage,Outcome.code]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.MsTake.RISCV64
