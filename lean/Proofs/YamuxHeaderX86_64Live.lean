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

end Libp2p.YamuxHeader.X86_64
