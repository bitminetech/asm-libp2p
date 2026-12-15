import Proofs.ConnOutRISCV64Unique
import Proofs.ConnOutRISCV64Finish

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem footprint (h : Delta p (changed c) s t) : Footprint c p s t := by
  intro a stack edits
  apply h
  intro x hx
  rcases hx with frame|⟨f,⟨j,rfl⟩|⟨off,j,rfl⟩|⟨j,rfl⟩⟩
  · have low : c.frameBase.toNat ≤ x.toNat := frame.1
    have high : x.toNat < c.frameBase.toNat + 176 := frame.2
    have eq : x = address c.frameBase (x.toNat-c.frameBase.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : x.toNat-c.frameBase.toNat < 2^64)]
      omega
    rw [eq]
    exact stack _ (by omega)
  · exact (edits f).1 j.val j.isLt
  · exact (edits f).2.1 off j.val j.isLt
  · exact (edits f).2.2 j.val j.isLt

theorem safe (e : Boundary c p s) : Safe c := by
  intro o ho
  have lim := (size e.valid).2
  have fixed (k : Nat) (hk : k+8 ≤ 176) : Span c.wholeFrame (address c.frameBase k) 8 := frameWord e k hk
  have bottom : Span c.wholeFrame c.frameBase 8 := fun j hj => frameAt e j (by omega)
  have loop (f : fits c.q) (i k : Nat) (bound : i+k = c.q.message.total)
      (h : o ∈ copying c i k) : Allowed c o := by
    induction k generalizing i with
    | zero =>
      simp [copying] at h
      subst o; simp [Allowed,event]
    | succ k ih =>
      rcases List.mem_append.mp h with h|h
      · simp at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Allowed,event]
        · left
          intro j hj
          have z : j = 0 := by omega
          subst j
          change c.wholeFrame.Contains (address (address (address c.frameBase 40) i) 0)
          rw [addr_add,addr_add]
          exact frameAt e _ (by omega)
        · exact .inr ⟨f,i,by omega,rfl,inside e (.intro f (.inr (.inr (atAddr _ (by omega)))))⟩
      exact ih _ (by omega) h
  by_cases f : fits c.q <;>
    simp only [localTrace,initial,between,afterCall,f,if_true,if_false,prepare,restore,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ho
  all_goals
    repeat' first | exact loop f 0 _ (Nat.zero_add _) ho | subst o | rcases ho with (ho|ho)

  all_goals simp [Allowed,event,bottom]
  all_goals first | exact fixed 16 (by decide) | exact fixed 24 (by decide) | exact fixed 32 (by decide)

end Libp2p.ConnOut.RISCV64
