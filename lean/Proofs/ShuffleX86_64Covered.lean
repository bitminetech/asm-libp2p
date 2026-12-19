import Requirements.ShuffleX86_64Equal
import Proofs.ShuffleX86_64Verified
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : Cpu}

theorem covered (_e : Entry b d r f s) : Covered b d r f s := by
  intro idx p k valid
  interval_cases idx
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
  · intro a h
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inr (.inr (.inr ⟨rfl,rfl,linkOffset b d r f s,by exact of_decide_eq_true rfl⟩))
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
    simp only [touches,List.mem_singleton] at h
    subst a
    exact .inl ⟨40,by exact of_decide_eq_true rfl,rfl⟩

end Libp2p.Shuffle.X86_64
