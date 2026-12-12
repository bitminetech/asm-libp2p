import Reference.SeenDelivered

namespace Libp2p.SeenDelivered

/-- The table offsets examined by a first-match search, including the
matching slot itself when the list contains the full-width query. -/
def consulted (peer : BitVec 64) (cursor : Nat) : List (BitVec 16) → List Nat
  | [] => []
  | slot :: rest =>
    cursor :: if slot.zeroExtend 64 = peer then [] else consulted peer (cursor + 2) rest

theorem membership_cons (peer : BitVec 64) (slot : BitVec 16) (rest : List (BitVec 16)) :
    membership peer (slot :: rest) =
      if slot.zeroExtend 64 = peer then 1 else membership peer rest := by
  by_cases hit : slot.zeroExtend 64 = peer
  · simp [membership, hit]
  · have reversed : peer ≠ slot.zeroExtend 64 := Ne.symm hit
    simp [membership, hit, reversed]

theorem consulted_bound (peer : BitVec 64) (entries : List (BitVec 16)) (cursor offset : Nat)
    (used : offset ∈ consulted peer cursor entries) :
    ∃ index < entries.length, offset = cursor + 2 * index := by
  induction entries generalizing cursor with
  | nil => simp [consulted] at used
  | cons slot rest ih =>
    simp only [consulted, List.mem_cons] at used
    rcases used with first | later
    · exact ⟨0, by simp, by simpa using first⟩
    · split at later
      · simp at later
      · rcases ih (cursor + 2) later with ⟨index, bound, atIndex⟩
        exact ⟨index + 1, by simpa using Nat.succ_lt_succ bound, by omega⟩

end Libp2p.SeenDelivered
