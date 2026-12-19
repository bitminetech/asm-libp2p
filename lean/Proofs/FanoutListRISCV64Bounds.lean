import Proofs.FanoutListRISCV64Verified
import Requirements.FanoutListRISCV64Equal
noncomputable section

namespace Libp2p.FanoutList.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem localTiming : sites.all (fun s => timingSafe s.scalar) = true := by
  decide +kernel

theorem pickBound (key : Shuffle.Key) (counter : Word) (n : Nat) :
    (Shuffle.choices key counter n).length ≤ n := by
  induction n generalizing counter with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ j =>
      rw [Shuffle.choices,List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem walkLength (c : Call) (n : Nat) :
    (walkEvents c n).length = 11*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold walkEvents at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.mul_succ]
    rfl

theorem localBound (c : Call) : (localEvents c).length ≤ 60 + 11*c.a.q.count := by
  have le := limit_bound c.a.q
  unfold localEvents drawEvents
  by_cases empty : c.a.q.previous = 0 <;> by_cases small : (pool c.a.q).length < c.a.q.degree <;>
    simp only [empty,small,if_true,if_false,List.length_append,walkLength,leadEvents,chooseEvents,setupEvents,
    compareEvents,lowerEvents,resumeEvents,stopEvents,publishEvents,restoreEvents,
    List.length_cons,List.length_nil] <;> omega

theorem bounded {d : Checkpoints} (run : Execution p c s d u) : Bounded c d := by
  refine ⟨localBound _,Candidates.RISCV64.cost _,?_⟩
  intro empty
  have fill := run.2.1
  rw [Fill,if_pos empty] at fill
  have draw := fill.2.2.2.1
  refine ⟨Candidates.RISCV64.cost _,?_⟩
  unfold picks
  exact Nat.le_trans (pickBound _ _ _) (draw.count.symm ▸ pool_bound c.a.q)

end Libp2p.FanoutList.RISCV64
