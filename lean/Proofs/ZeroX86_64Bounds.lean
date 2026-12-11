import Requirements.ZeroX86_64Equal
import Proofs.ZeroX86_64Reference

namespace Libp2p.Zero.X86_64

open X86

theorem addNat (base : Val) (n : Nat) (fit : base.toNat + n < 2^64) :
    (base + BitVec.ofNat 64 n).toNat = base.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64),
    Nat.mod_eq_of_lt fit]

theorem destinationNat (s : Cpu) (fits : Fits (descriptor s).toJob)
    (extent : s.regs.rsi.toNat + (descriptor s).extent.toNat ≤ 2^64)
    (nonempty : (descriptor s).count.toNat > 0) :
    (destination s).toNat = s.regs.rsi.toNat + (descriptor s).offset.toNat := by
  have valid := success_range fits
  change (descriptor s).offset.toNat + (descriptor s).count.toNat ≤ (descriptor s).extent.toNat at valid
  unfold destination
  simpa using addNat s.regs.rsi (descriptor s).offset.toNat (by omega)

theorem disjointStack {base : Val} {s : Cpu} {extent : Nat} (e : Entry base s extent)
    (good : valid (descriptor s) = true) {i k : Nat} (hi : i < 8)
    (hk : k < (descriptor s).count.toNat) :
    s.regs.rsp + BitVec.ofNat 64 i ≠ destination s + BitVec.ofNat 64 k := by
  have fit := (valid_iff _).mp good
  have cap := success_range fit
  change (descriptor s).offset.toNat + (descriptor s).count.toNat ≤ (descriptor s).extent.toNat at cap
  have span : s.regs.rsi.toNat + (descriptor s).extent.toNat ≤ 2^64 := by rw [e.matchExtent]; exact e.stateFit
  have stack : s.regs.rsp.toNat + 8 ≤ 2^64 := e.stackFit
  have dst := destinationNat s fit span (by omega)
  have word := addNat s.regs.rsp i (by omega)
  have byte := addNat (destination s) k (by omega)
  intro equal
  let a := destination s + BitVec.ofNat 64 k
  have atStack : (stackRegion s).Contains a := by
    change s.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat + 8
    change _ = a at equal
    rw [← equal, word]
    omega
  have atState : (stateRegion s extent).Contains a := by
    change s.regs.rsi.toNat ≤ a.toNat ∧ a.toNat < s.regs.rsi.toNat + extent
    change a.toNat = _ at byte
    rw [byte, dst, ← e.matchExtent]
    omega
  exact e.stackSeparate _ atStack atState

theorem dataBounds {base : Val} {s : Cpu} {extent : Nat} (e : Entry base s extent)
    {a : Access} (member : a ∈ callData (descriptor s) s.regs.rdi (destination s) s.regs.rsp) :
    InBounds s extent a := by
  have descriptorFit : s.regs.rdi.toNat + 24 ≤ 2^64 := e.descriptorFit
  have stateFit : s.regs.rsi.toNat + (descriptor s).extent.toNat ≤ 2^64 := by rw [e.matchExtent]; exact e.stateFit
  have stackFit : s.regs.rsp.toNat + 8 ≤ 2^64 := e.stackFit
  unfold callData at member
  rw [List.mem_append, List.mem_append] at member
  rcases member with (job | writes) | ret
  · unfold validationData at job
    rw [List.mem_append] at job
    have range : ∃ k, a = (false, s.regs.rdi + BitVec.ofNat 64 k, 8) ∧ k ≤ 16 := by
      rcases job with early | late
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at early
        rcases early with h | h
        · exact ⟨0, by simpa using h, by omega⟩
        · exact ⟨8, h, by omega⟩
      · split at late
        · simp at late
        · exact ⟨16, List.mem_singleton.mp late, by omega⟩
    obtain ⟨k, rfl, small⟩ := range
    intro i hi
    change i < 8 at hi
    change (s.regs.rdi + BitVec.ofNat 64 k).toNat + i < 2^64 ∧
      (Contains (descriptorRegion s) ((s.regs.rdi + BitVec.ofNat 64 k).toNat + i) ∨ _)
    rw [addNat _ _ (by omega)]
    exact ⟨by omega, Or.inl ⟨by change s.regs.rdi.toNat ≤ _; omega, by change _ < s.regs.rdi.toNat + 24; omega⟩⟩
  · split at writes
    · rename_i good
      have fit := (valid_iff _).mp good
      have cap := success_range fit
      change (descriptor s).offset.toNat + (descriptor s).count.toNat ≤ (descriptor s).extent.toNat at cap
      let n := (descriptor s).count.toNat
      let words := if decide ((descriptor s).offset &&& 7#64 = 0#64) = true then n / 8 else 0
      have enough : words * 8 ≤ n := by dsimp only [words]; split <;> omega
      change a ∈ (List.range words).map _ ++ (List.range (n - words * 8)).map _ at writes
      rw [List.mem_append] at writes
      rcases writes with word | byte
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp word
        have small := List.mem_range.mp hk
        have dst := destinationNat s fit stateFit (by omega)
        intro i hi
        change i < 8 at hi
        change (destination s + BitVec.ofNat 64 (8 * k)).toNat + i < 2^64 ∧
          Contains (stateRegion s extent) ((destination s + BitVec.ofNat 64 (8 * k)).toNat + i)
        rw [addNat _ _ (by omega), dst]
        change _ ∧ s.regs.rsi.toNat ≤ _ ∧ _ < s.regs.rsi.toNat + extent
        rw [← e.matchExtent]
        omega
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp byte
        have small := List.mem_range.mp hk
        have dst := destinationNat s fit stateFit (by omega)
        intro i hi
        change i < 1 at hi
        have addr : destination s + BitVec.ofNat 64 (8 * words) + BitVec.ofNat 64 k =
            destination s + BitVec.ofNat 64 (8 * words + k) := by rw [BitVec.ofNat_add, BitVec.add_assoc]
        change (destination s + BitVec.ofNat 64 (8 * words) + BitVec.ofNat 64 k).toNat + i < 2^64 ∧
          Contains (stateRegion s extent)
            ((destination s + BitVec.ofNat 64 (8 * words) + BitVec.ofNat 64 k).toNat + i)
        rw [addr, addNat _ _ (by omega), dst]
        change _ ∧ s.regs.rsi.toNat ≤ _ ∧ _ < s.regs.rsi.toNat + extent
        rw [← e.matchExtent]
        omega
    · simp at writes
  · rcases List.mem_singleton.mp ret with rfl
    intro i hi
    change i < 8 at hi
    change s.regs.rsp.toNat + i < 2^64 ∧ (_ ∨ Contains (stackRegion s) (s.regs.rsp.toNat + i))
    exact ⟨by omega, Or.inr ⟨by change s.regs.rsp.toNat ≤ _; omega,
      by change _ < s.regs.rsp.toNat + 8; omega⟩⟩

end Libp2p.Zero.X86_64
