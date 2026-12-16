import Reference.Dontwant

namespace Libp2p.Dontwant

@[simp] theorem name_length (q : Request) : (name q).length = q.count := by
  simp [name,payload]

@[simp] theorem entry_length (e : Entry) : e.name.length = e.length := by
  simp [Entry.name]

theorem outcome (q : Request) : Outcome q := by
  unfold Outcome reference
  induction q.entries with
  | nil => rfl
  | cons e es ih =>
    by_cases h : matchesID q e <;> simp [lookup,h,ih]

theorem count_bound {q : Request} (v : Valid q) : q.count ≤ 32 := by
  exact v.payload ▸ q.fits

theorem length_bound {q : Request} {e : Entry} (v : Valid q) (h : e ∈ q.entries) :
    e.length ≤ 32 := by have a := e.fits; rw [v.rows e h] at a; exact a

theorem record_step (p : Word) (q : Request) (i : Nat) :
    record p q (i+1) = record p q i + 48 := by
  simp [record,Nat.add_mul,BitVec.ofNat_add,BitVec.add_assoc]

theorem record_start (p : Word) (q : Request) :
    record p q 0 = p + (BitVec.ofNat 64 q.start +
      BitVec.ofNat 64 q.peer * BitVec.ofNat 64 q.entries.length * 48) := by
  simp [record,ring,DwRing.ringOffset,DwRing.recordSize,BitVec.ofNat_add,BitVec.ofNat_mul]

theorem slots {q : Request} (v : Valid q) : q.entries.length ≤ 4096 := v.layout.slotsBound

theorem within {q : Request} (v : Valid q) {i : Nat} (h : i < q.entries.length) :
    ring q + i * 48 + 48 ≤ q.extent ∧ (ring q + i * 48) % 8 = 0 := by
  have a := DwRing.aligned v.layout q.peer
  have b := DwRing.ringFits v.layout v.peer
  unfold DwRing.recordSize at b
  unfold ring
  omega

theorem eq_word {i j : Nat} (hi : i ≤ 4096) (hj : j ≤ 4096) :
    BitVec.ofNat 64 i = BitVec.ofNat 64 j ↔ i = j := by
  constructor
  · intro h
    have val := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show j < 2^64 by omega)] at val
    exact val
  · rintro rfl
    rfl

end Libp2p.Dontwant
