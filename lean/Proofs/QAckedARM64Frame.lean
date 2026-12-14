import Proofs.QAckedARM64Gate

namespace Libp2p.QAcked.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open VarintLength.ARM64 (read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree write64_canRead)

variable [placement : Placement]

set_option maxHeartbeats 1600000

omit placement in
theorem reference_miss (s : State) (q : QStreamOf.Lookup) (miss : q.result = 0) :
    referenceMemory s q = lookupMemory s q := by
  simp only [referenceMemory, changedWord, miss, if_true, lookupMemory]

omit placement in
theorem reference_hit (s : State) (q : QStreamOf.Lookup) (hit : q.result ≠ 0) :
    referenceMemory s q =
      (lookupMemory s q).write64 (flight s q)
        (remainingWord (s.mem.read64 (flight s q)) (count s)) := by
  simp only [referenceMemory, changedWord, if_neg hit, lookupMemory, flight]

omit placement in
private theorem spend_restores (s : State) (i : Fin 14) (h : i.val < 13) :
    (spent s 13).read64 (slot s i) = saved s i := by
  have member : i ∈ (List.finRange 14).take 13 := by
    rw [List.mem_take_iff_getElem]
    exact ⟨i.val, h, by simp; exact Fin.ext rfl⟩
  unfold spent
  let is := (List.finRange 14).take 13
  have nodup : is.Nodup := by decide +kernel
  have noClobber (xs : List (Fin 14)) (m : Memory) (avoid : i ∉ xs) :
      (xs.foldl (spill s) m).read64 (slot s i) = m.read64 (slot s i) := by
    induction xs generalizing m with
    | nil => rfl
    | cons j xs ih =>
      have distinct : i ≠ j := fun eq => avoid (eq ▸ List.mem_cons_self)
      have tail : i ∉ xs := fun hit => avoid (List.mem_cons_of_mem _ hit)
      change (xs.foldl (spill s) (spill s m j)).read64 (slot s i) = _
      rw [ih (spill s m j) tail]
      exact read64_write64_disjoint m _ _ _ (plainApart (slot_separate s i j distinct))
  have found (xs : List (Fin 14)) (m : Memory) (nodup : xs.Nodup) (seen : i ∈ xs) :
      (xs.foldl (spill s) m).read64 (slot s i) = saved s i := by
    induction xs generalizing m with
    | nil => cases seen
    | cons j xs ih =>
      change (xs.foldl (spill s) (spill s m j)).read64 (slot s i) = _
      have fresh := (List.nodup_cons.mp nodup).1
      have unique := (List.nodup_cons.mp nodup).2
      rw [List.mem_cons] at seen
      rcases seen with rfl | inside
      · rw [noClobber xs (spill s m i) fresh]
        exact read64_after_write64 m _ _
      · exact ih (spill s m j) unique inside
  exact found is s.mem nodup member

omit placement in
theorem lookup_restores (s : State) (q : QStreamOf.Lookup) (i : Fin 14)
    (h : i.val < 13) : (lookupMemory s q).read64 (slot s i) = saved s i := by
  have distinct : i ≠ 13 := by
    intro eq
    subst i
    omega
  unfold lookupMemory
  rw [read64_write64_disjoint _ _ _ _ (plainApart (slot_separate s i 13 distinct))]
  exact spend_restores s i h

theorem reference_restores {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) (i : Fin 14) (h : i.val < 12) :
    (referenceMemory s q).read64 (slot s i) = saved s i := by
  by_cases present : q.result = 0
  · rw [reference_miss s q present]
    exact lookup_restores s q i (by omega)
  · rw [reference_hit s q present]
    have inside := (flight_fits q present).1
    have apart : Disjoint (slot s i) 8 (flight s q) 8 := by
      intro a frame state
      exact e.stateFrame a (subspan inside state)
        (subspan (show 8 * i.val + 8 ≤ 112 by have := i.isLt; omega) frame)
    rw [read64_write64_disjoint _ _ _ _ (plainApart apart)]
    exact lookup_restores s q i (by omega)

theorem reference_canRead {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) (i : Fin 14) :
    (referenceMemory s q).canRead (slot s i) 8 = true := by
  have lookup := lookup_canRead s q _ _ (e.stackRead i)
  by_cases present : q.result = 0
  · rw [reference_miss s q present]; exact lookup
  · rw [reference_hit s q present]
    exact write64_canRead _ _ _ _ _ lookup

theorem reference_loaded {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) : HasImage base (referenceMemory s q) := by
  have code := lookup_preserves_image e
  by_cases present : q.result = 0
  · rw [reference_miss s q present]; exact code
  · intro i
    obtain ⟨aligned, execute, word⟩ := code i
    have bound := (flight_fits q present).1
    have fraction : Disjoint (site base i) 4 (flight s q) 8 := by
      intro a code data
      exact e.stateWrapper a (subspan bound data)
        (subspan (show 4 * i.val + 4 ≤ 128 by have := i.isLt; omega) code)
    have same : Agree (referenceMemory s q) (lookupMemory s q) (site base i) 4 := by
      rw [reference_hit s q present]
      exact Agree.write64 (fun _ _ => rfl) fraction
    exact ⟨aligned, same.canExec.trans execute, same.read32.trans word⟩

end Libp2p.QAcked.ARM64
