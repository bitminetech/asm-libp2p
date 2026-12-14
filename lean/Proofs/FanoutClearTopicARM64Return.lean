import Proofs.FanoutClearTopicARM64Loop

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)

set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

theorem slotInside {s : State} {i : Nat} (bound : i < 9) {a : Addr} (inside : Span (slot s i) 8 a) :
    Span (frame s) 80 a :=
  subspan (show 8*i + 8 ≤ 80 by omega) inside

theorem slotApart {s : State} {i j : Nat} (order : i < j) (bound : j < 9) :
    Disjoint (slot s i) 8 (slot s j) 8 :=
  distinctOffsets (show 8*i + 8 ≤ 8*j by omega) (show 8*j + 8 ≤ 2^64 by omega)

theorem spilledWord (s : State) (i : Fin 6) :
    (spilled s 6).read64 (slot s i.val) = s.readReg64 saved[i.val]! := by
  have split :
      spill s 6 =
        spill s i.val ++ (slot s i.val, s.readReg64 saved[i.val]!) ::
          (List.range' (i.val+1) (6-(i.val+1))).map (fun j => (slot s j, s.readReg64 saved[j]!)) := by
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by
      have := i.isLt
      omega
    rcases cases with h | h | h | h | h | h <;> rw [h] <;> rfl
  let put := (spilled s i.val).write64 (slot s i.val) (s.readReg64 saved[i.val]!)
  let tail := (List.range' (i.val+1) (6-(i.val+1))).map (fun j => (slot s j, s.readReg64 saved[j]!))
  have after : spilled s 6 = writeWords put tail := by
    simp only [spilled, split, writeWords, List.foldl_append, List.foldl_cons, put, tail]
  have agree : Agree (writeWords put tail) put (slot s i.val) 8 := by
    apply words_agree
    intro w inside
    obtain ⟨j, member, rfl⟩ := List.mem_map.mp inside
    have bound := List.mem_range'.mp member
    exact slotApart (by omega : i.val < j) (by omega : j < 9)
  rw [after, agree.read64]
  exact VarintLength.ARM64.read64_after_write64 _ _ _

theorem savedWord {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (i : Fin 6) :
    t.mem.read64 (slot s i.val) = s.readReg64 saved[i.val]! := by
  rw [h.memory]
  have bound : i.val < 9 := by have := i.isLt; omega
  have stateApart : Disjoint (slot s i.val) 8 (input s).state (input s).bytes :=
    fun a stack state => e.frameState a (slotInside bound stack) state
  have after : Agree (activeMemory s n) (writeWords (spilled s 6) (stateWrites s n)) (slot s i.val) 8 := by
    unfold activeMemory
    split
    · exact fun _ _ => rfl
    · exact (((show Agree _ _ _ _ from fun _ _ => rfl).write64
        (slotApart (by exact i.isLt) (by decide))).write64
        (slotApart (by have := i.isLt; omega) (by decide))).write64
        (slotApart (by have := i.isLt; omega) (by decide))
  rw [(after.trans (updatesFrame e.geometry _ h.bounded stateApart)).read64]
  exact spilledWord s i

end Libp2p.FanoutClearTopic.ARM64
