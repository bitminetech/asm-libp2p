import Models.YamuxHeaderX86_64Live

set_option linter.unusedSimpArgs false

namespace Libp2p.YamuxHeader.X86_64
open X86

theorem writeN_outside (m : Mem) (p a : Val) (v : Val) (n : Nat)
    (outside : ∀ i, i < n → a ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p v n).read a = m.read a := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    rw [Mem.writeN, ih]
    · exact Mem.read_write_ne m p a (v.setWidth 8) (by simpa using outside 0 (by omega))
    · intro i hi
      have apart := outside (1+i) (by omega)
      simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart

/-- One pre-return instruction leaves the destination pointer and all bytes
    outside the 12-byte destination unchanged. -/
theorem step_frame (s : Cpu) (k : Nat) (bound : k < 13) (running : s.ms = none) :
    let t := step (instructions[k]?.getD ⟨.ret, 1⟩) s
    t.regs.r8 = s.regs.r8 ∧ ∀ a, (∀ i, i < 12 → a ≠ s.regs.r8 + BitVec.ofNat 64 i) →
      t.mem.read a = s.mem.read a := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst k
  · have effect := load_r9_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := load_r10_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := load_r11_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := load_rcx_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := store_version_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1, effect.1]
    refine ⟨rfl, ?_⟩
    intro a outside
    apply writeN_outside
    intro i hi
    have apart := outside (0 + i) (by simp [Mem.writeSize, Size.bytes] at hi; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart
  · have effect := store_type_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1, effect.1]
    refine ⟨rfl, ?_⟩
    intro a outside
    apply writeN_outside
    intro i hi
    have apart := outside (1 + i) (by simp [Mem.writeSize, Size.bytes] at hi; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart
  · have effect := rotate_flags_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := store_flags_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1, effect.1]
    refine ⟨rfl, ?_⟩
    intro a outside
    apply writeN_outside
    intro i hi
    have apart := outside (2 + i) (by simp [Mem.writeSize, Size.bytes] at hi; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart
  · have effect := bswap_id_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := store_id_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1, effect.1]
    refine ⟨rfl, ?_⟩
    intro a outside
    apply writeN_outside
    intro i hi
    have apart := outside (4 + i) (by simp [Mem.writeSize, Size.bytes] at hi; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart
  · have effect := bswap_length_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp
  · have effect := store_length_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.2.2.1, effect.1]
    refine ⟨rfl, ?_⟩
    intro a outside
    apply writeN_outside
    intro i hi
    have apart := outside (8 + i) (by simp [Mem.writeSize, Size.bytes] at hi; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart
  · have effect := zero_effect s running
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [effect.1, effect.2.2.1]
    simp

theorem prefix_frame {base : Val} {s : Cpu} (running : s.ms = none) (pc : s.rip = base)
    (k : Nat) (bound : k < 14) :
    (executePrefix s k).regs.r8 = s.regs.r8 ∧ ∀ a,
      (∀ i, i < 12 → a ≠ s.regs.r8 + BitVec.ofNat 64 i) →
      (executePrefix s k).mem.read a = s.mem.read a := by
  induction k with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ k ih =>
    have prior := ih (by omega)
    have runningK := (all_ready running pc k (by omega)).1
    have current := step_frame (executePrefix s k) k (by omega) runningK
    simp only [executePrefix]
    refine ⟨current.1.trans prior.1, ?_⟩
    intro a outside
    have before : ∀ i, i < 12 → a ≠ (executePrefix s k).regs.r8 + BitVec.ofNat 64 i := by
      simpa [prior.1] using outside
    exact (current.2 a before).trans (prior.2 a outside)

theorem site_bounds (site : Fin 14) (j : Nat) (inside : j < instructions[site.val]!.len) :
    offsets[site.val]! + j < image.length := by
  obtain ⟨i, bound⟩ := site
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;>
    simp [instructions, offsets, image] at inside ⊢ <;> omega

theorem prefix_image {base : Val} {s : Cpu} (running : s.ms = none) (pc : s.rip = base)
    (loaded : ImageLoaded base s.mem)
    (apart : ∀ i, i < 12 → ∀ j, j < image.length →
      s.regs.r8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (k : Nat) (bound : k < 14) : ImageLoaded base (executePrefix s k).mem := by
  intro site
  have frame := (prefix_frame running pc k bound).2
  have bytes : codeBytes (executePrefix s k).mem (sitePC base site) instructions[site.val]!.len =
      codeBytes s.mem (sitePC base site) instructions[site.val]!.len := by
    unfold codeBytes
    apply List.map_congr_left
    intro j member
    have inside : j < instructions[site.val]!.len := by simpa using member
    have codeBound := site_bounds site j inside
    have outside : ∀ i, i < 12 → sitePC base site + BitVec.ofNat 64 j ≠
        s.regs.r8 + BitVec.ofNat 64 i := by
      intro i hi equal
      apply apart i hi (offsets[site.val]! + j) codeBound
      have e := equal.symm
      change s.regs.r8 + BitVec.ofNat 64 i =
        (base + BitVec.ofNat 64 offsets[site.val]!) + BitVec.ofNat 64 j at e
      simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using e
    rw [frame _ outside]
  exact bytes.trans (loaded site)

end Libp2p.YamuxHeader.X86_64
