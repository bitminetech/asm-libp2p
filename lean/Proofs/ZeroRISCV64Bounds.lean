import Requirements.ZeroRISCV64Equal
import Proofs.ZeroRISCV64Reference

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (DataAccess AccessWithin addr_offset_nat advanceAddress)

theorem entryReads {p base arg dst target inputs s} (e : Entry p base arg dst target inputs s) :
    DescriptorReads inputs arg := by
  intro off known
  have small : off = 0 ∨ off = 8 ∨ off = 16 := by simpa using known
  have room : (sign_extend (m := 64) off).toNat ≤ 16 ∧ (sign_extend (m := 64) off).toNat % 8 = 0 := by
    rcases small with rfl | rfl | rfl <;> decide
  have descriptorFit := e.descriptorValid
  let i := (sign_extend (m := 64) off).toNat
  have addr : arg + sign_extend (m := 64) off = arg + BitVec.ofNat 64 i := by simp [i]
  refine ⟨⟨⟨arg, 24⟩, e.descriptor, ?_⟩, ?_⟩
  · rw [addr]
    intro k hk
    rw [advanceAddress]
    exact Libp2p.VarintLength.RISCV64.region_contains_offset ⟨arg, 24⟩ descriptorFit _ (by change i + k < 24; omega)
  · rw [addr, addr_offset_nat (by omega)]
    have align := e.descriptorAligned
    change arg.toNat % 8 = 0 at align
    omega

theorem entryRange {p base arg dst target inputs s} (e : Entry p base arg dst target inputs s)
    (good : valid (readJob p s arg) = true) :
    Span ⟨dst, (readJob p s arg).extent.toNat⟩ (dst + (readJob p s arg).offset) (readJob p s arg).count.toNat := by
  let j := readJob p s arg
  have fit := success_range ((valid_iff j).mp good)
  change j.offset.toNat + j.count.toNat ≤ j.extent.toNat at fit
  intro i hi
  change i < j.count.toNat at hi
  have addr : dst + j.offset + BitVec.ofNat 64 i = dst + BitVec.ofNat 64 (j.offset.toNat + i) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  change (⟨dst, j.extent.toNat⟩ : Region).Contains (dst + j.offset + BitVec.ofNat 64 i)
  rw [addr]
  exact Libp2p.VarintLength.RISCV64.region_contains_offset ⟨dst, j.extent.toNat⟩ e.stateFit _ (by change j.offset.toNat + i < j.extent.toNat; omega)

private theorem writesWithin {dst : Address} {inputs : List Region} {output : Region}
    {wide : Bool} (n : Nat) (span : Span output dst (width wide * n)) :
    ∀ a ∈ writes wide n dst, AccessWithin inputs output a := by
  induction n generalizing dst with
  | zero => simp [writes]
  | succ n ih =>
    intro a mem
    simp only [writes, List.mem_cons] at mem
    rcases mem with rfl | rest
    · change Span output dst (width wide)
      exact fun i hi => span i (by rw [Nat.mul_succ]; omega)
    · apply ih _ a rest
      intro i hi
      rw [advanceAddress]
      exact span _ (by rw [Nat.mul_succ]; omega)

theorem dataWithin {p base arg dst target inputs s} (e : Entry p base arg dst target inputs s) :
    ∀ a ∈ callAccess (readJob p s arg) arg dst,
      AccessWithin inputs ⟨dst, (readJob p s arg).extent.toNat⟩ a := by
  intro a member
  let j := readJob p s arg
  unfold callAccess at member
  rcases List.mem_append.mp member with read | write
  · obtain ⟨off, known, rfl⟩ := List.mem_map.mp read
    have ok : off ∈ ([0, 8, 16] : List (BitVec 12)) := by
      by_cases h : j.extent.toNat < j.offset.toNat
      · change off ∈ List.map (fun x : Nat => BitVec.ofNat 12 x) ([0,8] ++ if j.extent.toNat < j.offset.toNat then [] else [16]) at known
        rw [if_pos h] at known
        change off ∈ ([0,8] : List (BitVec 12)) at known
        simp only [List.mem_cons, List.not_mem_nil, or_false] at known ⊢
        exact known.elim Or.inl (fun second => Or.inr (Or.inl second))
      · change off ∈ List.map (fun x : Nat => BitVec.ofNat 12 x) ([0,8] ++ if j.extent.toNat < j.offset.toNat then [] else [16]) at known
        rw [if_neg h] at known
        exact known
    exact (entryReads e off ok).1
  · split at write
    · rename_i good
      have range := entryRange e good
      let start := dst + j.offset
      let words := if wide j.offset then j.count.toNat / 8 else 0
      have room : 8 * words ≤ j.count.toNat := by dsimp only [words]; split <;> omega
      change a ∈ writes true words start ++ writes false (j.count.toNat - words * 8)
        (start + BitVec.ofNat 64 (8 * words)) at write
      rcases List.mem_append.mp write with ws | bs
      · exact writesWithin words (fun i hi => range i (by change i < 8 * words at hi; change i < j.count.toNat; omega)) _ ws
      · apply writesWithin (j.count.toNat - words * 8) _ _ bs
        intro i hi
        change i < 1 * (j.count.toNat - words * 8) at hi
        rw [advanceAddress]
        exact range _ (by change 8 * words + i < j.count.toNat; omega)
    · exact False.elim (List.not_mem_nil write)

theorem codeWithin {base : Address} (valid : (⟨base, executableExtent⟩ : Region).Valid) (i : Index) :
    Span ⟨base, executableExtent⟩ (sitePC base i) 4 :=
  code_span base valid _ 4 (site_bounds (siteMember i)).1

private theorem repeatedLength (body : List Index) (n : Nat) :
    (List.replicate n body).flatten.length = n * body.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

set_option linter.unusedSimpArgs false in
theorem callLength (j : WordJob) : (callSites j).length ≤ 15 + 5 * j.count.toNat := by
  unfold callSites validationTrace dispatchSites payloadSites iteration
  by_cases good : valid j = true <;> simp only [good, if_true, if_false]
  all_goals repeat' split
  all_goals simp [repeatedLength] <;> omega

end Libp2p.Zero.RISCV64
