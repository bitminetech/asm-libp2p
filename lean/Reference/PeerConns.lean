import Reference.PeerOther

namespace Libp2p.PeerConns

abbrev Entry := Libp2p.PeerOther.Entry
abbrev Geometry := Libp2p.PeerOther.Geometry
abbrev stride := Libp2p.PeerOther.stride
abbrev maxConnectionSlots := Libp2p.PeerOther.maxConnectionSlots

def qualifies (peer : BitVec 64) (entry : Entry) : Bool :=
  decide (entry.phase = 6#32 ∧ entry.peer = peer)

/-- Every open record bound to the selected peer contributes one connection. -/
def reference (peer : BitVec 64) (entries : List Entry) : Nat :=
  (entries.filter (qualifies peer)).length

@[simp] theorem reference_nil (peer : BitVec 64) : reference peer [] = 0 := rfl

theorem reference_cons (peer : BitVec 64) (entry : Entry) (tail : List Entry) :
    reference peer (entry :: tail) = reference peer tail + (if qualifies peer entry then 1 else 0) := by
  unfold reference
  cases h : qualifies peer entry <;> simp [h]

theorem reference_le_length (peer : BitVec 64) (entries : List Entry) :
    reference peer entries ≤ entries.length := by
  induction entries with
  | nil => simp
  | cons entry tail ih =>
    rw [reference_cons]
    split <;> simp only [List.length_cons] <;> omega

theorem boundary_vectors :
    reference 5 [] = 0 ∧
    reference 5 [⟨6, 5⟩, ⟨6, 5⟩] = 2 ∧
    reference 5 [⟨5, 5⟩, ⟨0x80000006, 5⟩, ⟨6, 0x100000005⟩] = 0 ∧
    reference 5 [⟨5, 5⟩, ⟨6, 0x100000005⟩, ⟨6, 5⟩] = 1 := by decide

end Libp2p.PeerConns
