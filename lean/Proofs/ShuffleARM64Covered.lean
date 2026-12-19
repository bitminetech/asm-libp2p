import Requirements.ShuffleARM64Equal
import Proofs.ShuffleARM64Verified

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : State}

theorem covered (_e : Entry b d r f s) : Covered b d r f s := by
  intro idx p k valid
  interval_cases idx
  · intro a h
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact .inl ⟨32,by exact of_decide_eq_true rfl,rfl⟩
    · exact .inl ⟨40,by exact of_decide_eq_true rfl,by simp [word,BitVec.add_assoc,Layout.plan]⟩
  · intro a h;cases h
  · intro a h;cases h
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inr (.inl ⟨rfl,⟨0,by exact of_decide_eq_true rfl,by simp [word,Layout.plan]⟩⟩)
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inr (.inl ⟨rfl,⟨8,by exact of_decide_eq_true rfl,rfl⟩⟩)
  · intro a h;cases h
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inl ⟨8,by exact of_decide_eq_true rfl,rfl⟩
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inl ⟨16,by exact of_decide_eq_true rfl,rfl⟩
  · intro a h;cases h
  · intro a h;cases h
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inl ⟨0,by exact of_decide_eq_true rfl,by simp [word,Layout.plan]⟩
  · intro a h;cases h
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inl ⟨24,by exact of_decide_eq_true rfl,rfl⟩
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inl ⟨8,by exact of_decide_eq_true rfl,rfl⟩
  · intro a h;cases h
  · intro a h;cases h
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inl ⟨0,by exact of_decide_eq_true rfl,by simp [word,Layout.plan]⟩
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inl ⟨16,by exact of_decide_eq_true rfl,rfl⟩
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inl ⟨24,by exact of_decide_eq_true rfl,rfl⟩
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inr (.inr (.inl ⟨rfl,p, (valid (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).1,rfl⟩))
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inr (.inr (.inl ⟨rfl,k, (valid (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).2,rfl⟩))
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inr (.inr (.inl ⟨rfl,p, (valid (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).1,rfl⟩))
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inr (.inr (.inl ⟨rfl,k, (valid (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).2,rfl⟩))
  · intro a h;cases h
  · intro a h;cases h
  · intro a h;cases h
  · intro a h
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact .inl ⟨32,by exact of_decide_eq_true rfl,rfl⟩
    · exact .inl ⟨40,by exact of_decide_eq_true rfl,by simp [word,BitVec.add_assoc,Layout.plan]⟩
  · intro a h;cases h

end Libp2p.Shuffle.ARM64
