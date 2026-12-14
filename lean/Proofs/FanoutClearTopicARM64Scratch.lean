import Proofs.FanoutClearTopicARM64EnterLeaf
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)

set_option maxHeartbeats 1200000 in
theorem write64Replace (m : Memory) (p old new : Addr) :
    (m.write64 p old).write64 p new = m.write64 p new := by
  have cells : ((m.write64 p old).write64 p new).cells = (m.write64 p new).cells := by
    funext a
    by_cases a0 : a = p + 0#64
    · subst a
      simp [Memory.write64, Memory.write8, Memory.rawPerm] <;> rcases m.cells p with _ | ⟨perm, byte⟩ <;> first | rfl | cases perm <;> rfl
    by_cases a1 : a = p + 1#64
    · subst a
      simp [Memory.write64, Memory.write8, Memory.rawPerm] <;> rcases m.cells (p + 1#64) with _ | ⟨perm, byte⟩ <;> first | rfl | cases perm <;> rfl
    by_cases a2 : a = p + 2#64
    · subst a
      simp [Memory.write64, Memory.write8, Memory.rawPerm] <;> rcases m.cells (p + 2#64) with _ | ⟨perm, byte⟩ <;> first | rfl | cases perm <;> rfl
    by_cases a3 : a = p + 3#64
    · subst a
      simp [Memory.write64, Memory.write8, Memory.rawPerm] <;> rcases m.cells (p + 3#64) with _ | ⟨perm, byte⟩ <;> first | rfl | cases perm <;> rfl
    by_cases a4 : a = p + 4#64
    · subst a
      simp [Memory.write64, Memory.write8, Memory.rawPerm] <;> rcases m.cells (p + 4#64) with _ | ⟨perm, byte⟩ <;> first | rfl | cases perm <;> rfl
    by_cases a5 : a = p + 5#64
    · subst a
      simp [Memory.write64, Memory.write8, Memory.rawPerm] <;> rcases m.cells (p + 5#64) with _ | ⟨perm, byte⟩ <;> first | rfl | cases perm <;> rfl
    by_cases a6 : a = p + 6#64
    · subst a
      simp [Memory.write64, Memory.write8, Memory.rawPerm] <;> rcases m.cells (p + 6#64) with _ | ⟨perm, byte⟩ <;> first | rfl | cases perm <;> rfl
    by_cases a7 : a = p + 7#64
    · subst a
      simp [Memory.write64, Memory.write8, Memory.rawPerm] <;> rcases m.cells (p + 7#64) with _ | ⟨perm, byte⟩ <;> first | rfl | cases perm <;> rfl
    simp only [Memory.write64, Memory.write8, if_neg a0, if_neg a1, if_neg a2, if_neg a3,
      if_neg a4, if_neg a5, if_neg a6, if_neg a7]
  exact congrArg Memory.mk cells

theorem write64Swap (m : Memory) (p q old new : Addr) (apart : Disjoint p 8 q 8) :
    (m.write64 p old).write64 q new = (m.write64 q new).write64 p old :=
  VarintLength.ARM64.write64_commute m p q old new (fun i j same =>
    apart _ ⟨j, j.isLt, same⟩ ⟨i, i.isLt, rfl⟩)

def scratch (s : State) (m : Memory) (n : Nat) : Memory :=
  (writtenIndices s m n).write64 (slot s 8) (BitVec.ofNat 64 ((input s).flagsOffset n))

theorem scratchReplaces (s : State) (m : Memory) (old n : Nat) :
    scratch s (scratch s m old) n = scratch s m n := by
  have a : Disjoint (slot s 6) 8 (slot s 7) 8 := slotApart (by decide) (by decide)
  have b : Disjoint (slot s 6) 8 (slot s 8) 8 := slotApart (by decide) (by decide)
  have c : Disjoint (slot s 7) 8 (slot s 8) 8 := slotApart (by decide) (by decide)
  have flip {p q : Addr} (h : Disjoint p 8 q 8) : Disjoint q 8 p 8 :=
    fun addr qRegion pRegion => h addr pRegion qRegion
  unfold scratch writtenIndices
  rw [write64Swap _ _ _ _ _ (flip b), write64Swap _ _ _ _ _ (flip a), write64Replace,
    write64Swap _ _ _ _ _ (flip c), write64Replace, write64Replace]

theorem scratchUpdated {base : Addr} {s t final : State} {n : Nat}
    (h : Header base s t n) (r : Returned base s t final n) :
    final.mem = scratch s (writeWords (spilled s 6) (stateWrites s n)) n := by
  rw [r.memory]
  change scratch s t.mem n = _
  rw [h.memory, activeMemory]
  split
  · rfl
  · exact scratchReplaces _ _ _ _

theorem scratchCommutes {s : State} (m : Memory) (n : Nat) {dst value : Addr}
    (outside : Disjoint (frame s) 80 dst 8) :
    (scratch s m n).write64 dst value = scratch s (m.write64 dst value) n := by
  have word {i : Nat} (inside : i < 9) : Disjoint (slot s i) 8 dst 8 :=
    fun a stack data => outside a (subspan (show 8*i+8 ≤ 80 by omega) stack) data
  unfold scratch writtenIndices
  rw [write64Swap _ _ _ _ _ (word (by decide : 8 < 9)),
    write64Swap _ _ _ _ _ (word (by decide : 7 < 9)),
    write64Swap _ _ _ _ _ (word (by decide : 6 < 9))]

def iterationWrites (s : State) (n : Nat) : List (Addr × Addr) :=
  if member ((input s).flags n) then [((input s).flagsAddress n, clear ((input s).flags n)),
    ((input s).countAddress, BitVec.ofNat 64 ((input s).remaining (n+1)))] else []

theorem iterationWritesPrefix (s : State) (n : Nat) :
    stateWrites s (n+1) = stateWrites s n ++ iterationWrites s n := by
  cases hit : member ((input s).flags n) <;> simp [stateWrites, Input.updates, iterationWrites, hit]

set_option maxHeartbeats 1800000 in
theorem iterationMemory {base : Addr} {s t final : State} {n : Nat}
    (e : Entry base s) (h : Header base s t n) (r : Returned base s t final n)
    (valid : n < (input s).peers) :
    writeWords final.mem (iterationWrites s n) = activeMemory s (n+1) := by
  rw [scratchUpdated h r, activeMemory, if_neg (Nat.succ_ne_zero n), iterationWritesPrefix]
  change writeWords (scratch s (writeWords (spilled s 6) (stateWrites s n)) n) (iterationWrites s n) =
    scratch s (writeWords (spilled s 6) (stateWrites s n ++ iterationWrites s n)) n
  simp only [writeWords, List.foldl_append]
  change (iterationWrites s n).foldl (fun m (p,v) => m.write64 p v)
      (scratch s (writeWords (spilled s 6) (stateWrites s n)) n) =
    scratch s ((iterationWrites s n).foldl (fun m (p,v) => m.write64 p v)
      (writeWords (spilled s 6) (stateWrites s n))) n
  unfold iterationWrites
  split
  · have flags : Disjoint (frame s) 80 ((input s).flagsAddress n) 8 :=
      fun a stack data => e.frameState a stack (subspan (flagsFits e.geometry valid) data)
    have count : Disjoint (frame s) 80 (input s).countAddress 8 :=
      fun a stack data => e.frameState a stack (subspan (countFits e.geometry) data)
    simp only [List.foldl_cons, List.foldl_nil]
    rw [scratchCommutes _ _ flags, scratchCommutes _ _ count]
  · rfl

end Libp2p.FanoutClearTopic.ARM64
