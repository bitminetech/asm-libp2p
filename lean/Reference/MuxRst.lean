import Init.Data.BitVec.Bitblast
import Lean.Elab.Tactic.Omega

namespace Libp2p.MuxRst

abbrev Word := BitVec 64
abbrev ResetWord := BitVec 32

def connectionQueueOffset : Nat := 1632
def queueBytes : Nat := 32
def inputBytes : Nat := 8
def capacity : Nat := 6

def hasRoom (count : Word) : Bool := count.ult 6

def slotOffset (count : Word) : Nat := 8 + 4 * count.toNat

def nextCount (count : Word) : Word :=
  if hasRoom count then count + 1 else count

def nextSlot (count : Word) (resetWord : ResetWord) (index : Nat) (current : ResetWord) :
    ResetWord :=
  if hasRoom count && index == count.toNat then resetWord else current

theorem count_lt_capacity {count : Word} (room : hasRoom count = true) :
    count.toNat < capacity := by
  simpa [hasRoom, capacity, BitVec.ult] using room

theorem slot_fits {count : Word} (room : hasRoom count = true) :
    slotOffset count % 4 = 0 ∧ slotOffset count + 4 ≤ queueBytes := by
  have bounded := count_lt_capacity room
  unfold slotOffset queueBytes capacity at *
  omega

theorem nextCount_fits {count : Word} (room : hasRoom count = true) :
    (nextCount count).toNat = count.toNat + 1 ∧ (nextCount count).toNat ≤ capacity := by
  have bounded := count_lt_capacity room
  rw [nextCount, if_pos room, BitVec.toNat_add]
  change (count.toNat + 1) % (2^64) = count.toNat + 1 ∧
    (count.toNat + 1) % (2^64) ≤ capacity
  unfold capacity at *
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem full_unchanged {count : Word} (full : hasRoom count = false)
    (resetWord current : ResetWord) (index : Nat) :
    nextCount count = count ∧ nextSlot count resetWord index current = current := by
  simp [nextCount, nextSlot, full]

theorem append_target {count : Word} (room : hasRoom count = true)
    (resetWord current : ResetWord) :
    nextSlot count resetWord count.toNat current = resetWord := by
  simp [nextSlot, room]

theorem append_others {count : Word} (resetWord current : ResetWord) {index : Nat}
    (different : index ≠ count.toNat) :
    nextSlot count resetWord index current = current := by
  simp [nextSlot, different]

end Libp2p.MuxRst
