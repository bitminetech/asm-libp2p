import Proofs.CopyX86_64Frame

namespace Libp2p.Copy.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation observe)

theorem observeDescriptor (s : Cpu) (site : Site) (entry : site.val < 32) :
    Observation.access (observe s instructions[site.val]!) = descriptorAccess s.regs.rdi site := by
  have all :
    site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨ site.val = 5 ∨
    site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨ site.val = 10 ∨ site.val = 11 ∨
    site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨ site.val = 15 ∨ site.val = 16 ∨ site.val = 17 ∨
    site.val = 18 ∨ site.val = 19 ∨ site.val = 20 ∨ site.val = 21 ∨ site.val = 22 ∨ site.val = 23 ∨
    site.val = 24 ∨ site.val = 25 ∨ site.val = 26 ∨ site.val = 27 ∨ site.val = 28 ∨ site.val = 29 ∨
    site.val = 30 ∨ site.val = 31 := by omega
  rcases all with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    simp [Observation.access, descriptorAccess, descriptorOffset, h, instructions,
      observe, Ea.addr, Ea.offset, Regs.get]

theorem Run.validationAccess {base : Val} {s t : Cpu} {sites : List Site} (run : Run base sites s t)
    (bounded : ∀ i ∈ sites, i.val < 32) :
    (logEvents sites s).map Observation.access = sites.map (descriptorAccess s.regs.rdi) := by
  induction run with
  | refl => rfl
  | @next i s a t tail one rest ih =>
    have inHeader := bounded i List.mem_cons_self
    have frame := (Run.next one (.refl _)).saves
      (fun j h => Nat.lt_trans (bounded j (by
        simp only [List.mem_singleton] at h
        subst j
        exact List.mem_cons_self)) (by decide))
    cases one
    simp only [logEvents, List.map_cons, observeDescriptor s i inHeader,
      ih (fun j h => bounded j (List.mem_cons_of_mem _ h)), frame.2.2.2.2.2.2.2]

theorem descriptorContained {descriptor : Val} {site : Site} {p : Val} {n : Nat}
    (access : (descriptorAccess descriptor site).1 = some (p, n)) :
    ∀ j < n, ∃ k < 48, p + BitVec.ofNat 64 j = descriptor + BitVec.ofNat 64 k := by
  unfold descriptorAccess at access
  have known : ∀ d ∈ descriptorOffset site, ∃ k ≤ 40, d = BitVec.ofNat 64 k := by
    unfold descriptorOffset
    split <;> simp
    all_goals
      first
      | exact ⟨40, by decide, rfl⟩
      | exact ⟨32, by decide, rfl⟩
      | exact ⟨16, by decide, rfl⟩
      | exact ⟨24, by decide, rfl⟩
      | exact ⟨8, by decide, rfl⟩
      | exact ⟨0, by decide, rfl⟩
  cases offset : descriptorOffset site with
  | none => rw [offset] at access; cases access
  | some d =>
    rw [offset] at access
    have eq := Option.some.inj access
    obtain ⟨k, bound, value⟩ := known d (by simp [offset])
    cases eq
    intro j inside
    exact ⟨k + j, by omega, by rw [value, BitVec.add_assoc, ← BitVec.ofNat_add]⟩

end Libp2p.Copy.X86_64
