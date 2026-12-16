import Proofs.ScoreDeliveryRISCV64Restore
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



def Allowed (c : Call) (xs : List Observation) :=
  ∀ o ∈ xs, ∀ a n, o.data = some (a,n) → c.readable a n

theorem Allowed.join {xs ys : List Observation} (h : Allowed c xs) (k : Allowed c ys) :
    Allowed c (xs ++ ys) := by
  intro o ho
  exact (List.mem_append.mp ho).elim (h o) (k o)

theorem Allowed.nil : Allowed c [] := by simp [Allowed]

theorem Allowed.cond {test : Prop} [Decidable test] {xs ys : List Observation}
    (h : Allowed c xs) (k : Allowed c ys) : Allowed c (if test then xs else ys) := by
  split <;> assumption

local macro "checkAccess" : tactic => `(tactic|
  (intro o ho a n data
   simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
   repeat' (apply Or.elim ho <;> clear ho <;> intro ho)
   all_goals subst o; simp [event] at data
   all_goals obtain ⟨ha,hn⟩ := data; subst a; subst n; simp [Call.readable,Call.writable,Call.localWord,Call.counter]))

theorem safeVisits (c : Call) : Allowed c (visits c) := by
  unfold visits route
  repeat' first | apply Allowed.cond | apply Allowed.join
  all_goals checkAccess

theorem safeSuffix (c : Call) (a old cap : Word) (ok : c.counter a) : Allowed c (suffix c a old cap) := by
  rcases ok with rfl|rfl
  all_goals
    unfold suffix reload path nanPath orderedPath
    repeat' first | apply Allowed.cond | apply Allowed.join | exact Allowed.nil
    all_goals checkAccess

theorem safe (c : Call) : Safe c := by
  change Allowed c (events c)
  unfold events
  have a : Allowed c (start c) := by unfold start; checkAccess
  have b : Allowed c (firstPrep c) := by unfold firstPrep; checkAccess
  have d : Allowed c (meshPrep c) := by unfold meshPrep; checkAccess
  have i : Allowed c (invoke c) := by unfold invoke; checkAccess
  have g : Allowed c (testMesh c) := by unfold testMesh; checkAccess
  have k : Allowed c (epilogue c) := by unfold epilogue; checkAccess
  have left := (b.join i).join (safeSuffix c c.firstPtr c.q.firstCount c.q.firstCap (.inl rfl))
  have right := ((d.join i).join (safeSuffix c c.meshPtr c.q.meshCount c.q.meshCap (.inr rfl))).join g
  exact (safeVisits c).join (.cond ((((a.join (.cond .nil left)).join g).join (.cond right .nil)).join k) .nil)

theorem boundSuffix (c : Call) (a old cap : Word) : (suffix c a old cap).length ≤ 18 := by
  unfold suffix reload path nanPath orderedPath
  repeat first | split | simp only [List.length_append,List.length_cons,List.length_nil] | omega

theorem bound (c : Call) : (events c).length ≤ 94 := by
  have init : (visits c).length ≤ 26 := by
    unfold visits route
    repeat first | split | simp only [List.length_append,List.length_cons,List.length_nil] | omega
  have x := boundSuffix c c.firstPtr c.q.firstCount c.q.firstCap
  have y := boundSuffix c c.meshPtr c.q.meshCount c.q.meshCap
  unfold events start firstPrep meshPrep invoke testMesh epilogue
  repeat first | split | simp only [List.length_append,List.length_cons,List.length_nil] | omega

end Libp2p.ScoreDelivery.RISCV64
