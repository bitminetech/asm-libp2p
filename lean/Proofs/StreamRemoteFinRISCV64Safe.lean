import Proofs.StreamRemoteFinRISCV64Ready
noncomputable section
namespace Libp2p.StreamRemoteFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem footprint (e : Boundary c p s) : Footprint c p s (result c p s) := by
  have same : Footprint c p s s := fun _ _ => rfl
  unfold result reference
  split
  · exact same
  split
  · split
    · rename_i hf
      have a := footprintStep e same (a:=c.actions+16) (.inr (.inl rfl)) (word (c.q.count+24))
      have b := footprintStep e a (a:=c.dst) (.inr (.inr ⟨hf,.inl rfl⟩)) 24
      have d := footprintStep e b (a:=c.dst+8) (.inr (.inr ⟨hf,.inr (.inl rfl)⟩)) 14
      have g := footprintStep e d (a:=c.dst+16) (.inr (.inr ⟨hf,.inr (.inr rfl)⟩)) c.q.handle
      exact footprintStep e g (a:=c.state+24) (.inl rfl) _
    exact same
  exact footprintStep e same (a:=c.state+24) (.inl rfl) _

theorem bound (c : Call) : (events c).length ≤ 36 := by
  unfold events route
  repeat' split
  all_goals simp

theorem safe (c : Call) : Safe c := by
  intro o ho a n data
  have facts : (a = c.state+24 ∨ a = c.state+32 ∨ a = c.actions ∨ a = c.actions+8 ∨
      a = c.actions+16 ∨ a = c.input ∨ (fits c.q ∧ (a = c.dst ∨ a = c.dst+8 ∨ a = c.dst+16))) ∧ n = 8 := by
    unfold events route at ho
    repeat' split at ho
    all_goals
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ho
      repeat' (apply Or.elim ho <;> clear ho <;> intro ho)
      all_goals subst o; simp [event] at data
      all_goals obtain ⟨rfl,rfl⟩ := data; simp_all
  rcases facts with ⟨d,rfl⟩
  refine ⟨rfl,?_⟩
  rcases d with h|h|h|h|h|h|h
  all_goals first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr (.inl h))) | exact .inr (.inr (.inr (.inr (.inl h)))) | exact .inr (.inr (.inr (.inr (.inr (.inl h))))) | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))

end Libp2p.StreamRemoteFin.RISCV64
