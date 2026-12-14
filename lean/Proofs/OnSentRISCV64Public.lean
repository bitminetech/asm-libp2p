import Proofs.OnSentRISCV64Execution

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 24}

variable {q : Mapping}

private theorem referenceCongruent (g : Conn.Geometry) (h k x y : Address) (a b : Nat → Word)
    (handle : h = k) (count : x = y)
    (fields : ∀ i < g.count, ∀ f, f = 0 ∨ f = inflightField →
      a (g.start + i * Conn.stride + f) = b (g.start + i * Conn.stride + f)) :
    reference ⟨g, h, x⟩ a = reference ⟨g, k, y⟩ b := by
  subst k y
  unfold reference Conn.lookup
  dsimp only
  by_cases inside : h.toNat % 2^32 < g.count
  · have header := fields _ inside 0 (.inl rfl)
    rw [Nat.add_zero] at header
    rw [if_pos inside, if_pos inside, header]
    split
    · rw [fields _ inside inflightField (.inr rfl)]
    · rfl
  · simp [inside]

theorem changeEq (pub : Public c p q s t) : c.change p s = c.change q t :=
  referenceCongruent c.geometry (c.request p s).event.connection (c.request q t).event.connection
    (c.request p s).event.count (c.request q t).event.count (c.wordsAt p s) (c.wordsAt q t)
    pub.1 pub.2.1 pub.2.2

theorem inflightEq (e : Entry c p s) (pub : Public c p q s t) {v : Change}
    (found : c.change p s = some v) : c.wordsAt p s v.address = c.wordsAt q t v.address := by
  obtain ⟨k, hk, addr, _⟩ := update_slot (input := c.request p s) (words := c.wordsAt p s) found e.geometry
  rw [addr]
  exact pub.2.2 k hk _ (.inr rfl)

theorem lookupTrace (e : Entry c p s) (pub : Public c p q s t) :
    Conn.RISCV64.trace c.lookup p s = Conn.RISCV64.trace c.lookup q t := by
  let slot := Conn.RISCV64.leafCall c.lookup
  have handle : slot.handle p s = slot.handle q t := pub.1
  have headers (inside : Slot.low32 (slot.handle p s) < Slot.countWord slot.table) :
      slot.header p s = slot.header q t := by
    have valid : Slot.ValidTable c.extent slot.table := Conn.valid_slot e.geometry
    have index : Slot.Handle.index (slot.handle p s) < slot.table.count := by
      simpa only [BitVec.lt_def, Slot.low32_nat, Slot.countWord, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Slot.count_lt_word valid)] using inside
    have low : Slot.low32 (slot.handle p s) = BitVec.ofNat 64 (Slot.Handle.index (slot.handle p s)) := by
      rw [← Slot.low32_nat]
      exact (BitVec.ofNat_toNat 64 _).symm
    unfold Slot.RISCV64.Call.header
    rw [← handle, Slot.offsetWord, low, (Slot.recordOffset_word _ valid index).1]
    have word := pub.2.2 _ index 0 (.inl rfl)
    rw [Nat.add_zero] at word
    exact word
  rw [Conn.RISCV64.trace, Conn.RISCV64.trace, Conn.RISCV64.leafTrace_eq (c := c.lookup) handle headers]

theorem publicTrace (e : Entry c p s) (pub : Public c p q s t) :
    fullTrace c p s = fullTrace c q t := by
  have same := changeEq pub
  have data (k : Fin 24) : expected c p s k = expected c q t k := by
    unfold expected
    rw [same]
  have tail : suffix c p s = suffix c q t := by
    unfold suffix
    rw [← same]
    cases h : c.change p s with
    | none => rfl
    | some v =>
      simp only [pub.2.1, inflightEq e pub h]
  simp only [fullTrace, lookupTrace e pub, data, tail]

theorem timing (c : Call) (p : Mapping) (s : Machine) :
    (fullTrace c p s).length = 7 + (Conn.RISCV64.trace c.lookup p s).length +
      (match c.change p s with
        | none => 6
        | some v => if (c.request p s).event.count.toNat < (c.wordsAt p s v.address).toNat then 15 else 16) := by
  cases h : c.change p s with
  | none => simp [fullTrace, suffix, setupPath, h] <;> omega
  | some v =>
    by_cases cmp : (c.request p s).event.count.toNat < (c.wordsAt p s v.address).toNat <;>
      simp [fullTrace, suffix, setupPath, h, cmp] <;> omega

end Libp2p.OnSent.RISCV64
