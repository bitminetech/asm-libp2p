import Proofs.IdxDelRISCV64Sides
noncomputable section
namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem choosePath (e : Boundary c p s) {i k : Nat} {x : Entry}
    (hk : k < i) (hi : i < c.q.slots)
    (inv : Frame c p s t 53 (word (pos c.q k)) (some (word (pos c.q i))) ∧
      t.regs.get? .x6 = some (word (home c.q x)) ∧ t.regs.get? .x5 = some (word x.index)) :
    ∃ u, Segment c.base c.caller t (decideTrace c.base (pos c.q k) (pos c.q i) (home c.q x)) u ∧
      u.mem = t.mem ∧
      (if crosses c.q.slots (pos c.q k) (pos c.q i) (home c.q x) then
        Frame c p s u 59 (word (pos c.q k)) (some (word (pos c.q i))) ∧ u.regs.get? .x5 = some (word x.index)
       else Frame c p s u 49 (word (pos c.q k)) (some (word (pos c.q i)))) := by
  simp only [crosses_pos e.valid hk hi x]
  have hh := Nat.le_trans (Nat.le_of_lt (pos_lt e.valid k)) e.valid.upper
  have hj := Nat.le_trans (Nat.le_of_lt (pos_lt e.valid i)) e.valid.upper
  have ho := Nat.le_trans (Nat.le_of_lt (home_lt e.valid x)) e.valid.upper
  by_cases c0 : pos c.q i < pos c.q k
  · have p : ¬ pos c.q k ≤ pos c.q i := by omega
    by_cases c1 : pos c.q k < home c.q x
    · have l : ¬ home c.q x ≤ pos c.q k := by omega
      simp only [if_neg p,l,false_and,if_false]
      obtain ⟨u,path,ready,mu⟩ := side3 e hh hj ho c0 c1 inv
      exact ⟨u,path,mu,ready⟩
    · have l : home c.q x ≤ pos c.q k := by omega
      by_cases c2 : pos c.q i < home c.q x
      · simp only [if_neg p,l,c2,and_self,if_true]
        obtain ⟨u,path,ready,mu⟩ := side5 e hh hj ho c0 c1 c2 inv
        exact ⟨u,path,mu.2,ready,mu.1⟩
      · simp only [if_neg p,l,c2,and_false,if_false]
        obtain ⟨u,path,ready,mu⟩ := side4 e hh hj ho c0 c1 c2 inv
        exact ⟨u,path,mu,ready⟩
  · have p : pos c.q k ≤ pos c.q i := by omega
    by_cases c1 : pos c.q k < home c.q x
    · have l : ¬ home c.q x ≤ pos c.q k := by omega
      by_cases c2 : pos c.q i < home c.q x
      · simp only [if_pos p,l,c2,or_true,if_true]
        obtain ⟨u,path,ready,mu⟩ := side1 e hh hj ho c0 c1 c2 inv
        exact ⟨u,path,mu.2,ready,mu.1⟩
      · simp only [if_pos p,l,c2,or_self,if_false]
        obtain ⟨u,path,ready,mu⟩ := side2 e hh hj ho c0 c1 c2 inv
        exact ⟨u,path,mu,ready⟩
    · have l : home c.q x ≤ pos c.q k := by omega
      simp only [if_pos p,l,true_or,if_true]
      obtain ⟨u,path,ready,mu⟩ := side0 e hh hj ho c0 c1 inv
      exact ⟨u,path,mu.2,ready,mu.1⟩

end Libp2p.IdxDel.RISCV64
