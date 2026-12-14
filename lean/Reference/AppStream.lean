import Reference.Stream

namespace Libp2p.AppStream

def kindField : Nat := 32
def flagsField : Nat := 24
def applicationKind : BitVec 64 := 3

/-- A live stream is visible to application operations after its report bit is set. -/
def reported (flags : BitVec 64) : Bool := flags.getLsbD 7

def visibleOffset (slot : Nat) (readWord : Nat → BitVec 64) : Nat :=
  if slot ≠ 0 ∧ readWord (slot + kindField) = applicationKind ∧
      reported (readWord (slot + flagsField)) then slot else 0

def lookup (g : Stream.Geometry) (readWord : Nat → BitVec 64) (handle : BitVec 64) : Nat :=
  visibleOffset (Stream.lookup g readWord handle) readWord

theorem lookupLive_congr (g : Stream.Geometry) (handle : BitVec 64)
    (left right : Nat → BitVec 64)
    (same : handle.toNat % 2^32 < g.count →
      left (g.start + handle.toNat % 2^32 * Stream.stride) =
        right (g.start + handle.toNat % 2^32 * Stream.stride)) :
    Stream.lookup g left handle = Stream.lookup g right handle := by
  unfold Stream.lookup
  dsimp only
  by_cases validIndex : handle.toNat % 2^32 < g.count
  · simp only [if_pos validIndex, same validIndex]
  · simp only [if_neg validIndex]

theorem visibleOffset_eq {slot : Nat} {readWord : Nat → BitVec 64} :
    visibleOffset slot readWord = slot ∧ slot ≠ 0 ↔
      slot ≠ 0 ∧ readWord (slot + kindField) = applicationKind ∧
        reported (readWord (slot + flagsField)) := by
  unfold visibleOffset
  let visible := slot ≠ 0 ∧ readWord (slot + kindField) = applicationKind ∧
    reported (readWord (slot + flagsField)) = true
  change (if visible then slot else 0) = slot ∧ slot ≠ 0 ↔ visible
  by_cases h : visible
  · rw [if_pos h]
    exact ⟨fun _ => h, fun hk => ⟨rfl, hk.1⟩⟩
  · rw [if_neg h]
    exact ⟨fun ⟨zero, live⟩ => (live zero.symm).elim, fun hh => (h hh).elim⟩

theorem liveOffset_geometry {extent : Nat} {g : Stream.Geometry} (valid : Stream.Valid extent g)
    (readWord : Nat → BitVec 64) (handle : BitVec 64)
    (present : Stream.lookup g readWord handle ≠ 0) :
    let slot := Stream.lookup g readWord handle
    slot % 8 = 0 ∧ slot + Stream.stride ≤ extent := by
  let index := handle.toNat % 2^32
  let offset := g.start + index * Stream.stride
  let header := (readWord offset).toNat
  change (if index < g.count then
    if header % 2^32 = handle.toNat / 2^32 ∧ header / 2^32 ≠ 0 then offset else 0
    else 0) ≠ 0 at present
  change (if index < g.count then
    if header % 2^32 = handle.toNat / 2^32 ∧ header / 2^32 ≠ 0 then offset else 0
    else 0) % 8 = 0 ∧ (Stream.lookup g readWord handle) + Stream.stride ≤ extent
  by_cases hi : index < g.count
  · by_cases hh : header % 2^32 = handle.toNat / 2^32 ∧ header / 2^32 ≠ 0
    · have hLookup : Stream.lookup g readWord handle = offset := by
        change (if index < g.count then
          if header % 2^32 = handle.toNat / 2^32 ∧ header / 2^32 ≠ 0 then offset else 0
          else 0) = offset
        rw [if_pos hi, if_pos hh]
      rw [if_pos hi, if_pos hh, hLookup]
      have aligned := valid.aligned
      have fits := valid.inState
      dsimp only [offset]
      unfold Stream.stride at fits ⊢
      constructor <;> omega
    · rw [if_pos hi, if_neg hh] at present
      exact (present rfl).elim
  · rw [if_neg hi] at present
    exact (present rfl).elim

theorem lookup_inside {extent : Nat} {g : Stream.Geometry} (valid : Stream.Valid extent g)
    (readWord : Nat → BitVec 64) (handle : BitVec 64)
    (present : lookup g readWord handle ≠ 0) :
    lookup g readWord handle % 8 = 0 ∧ lookup g readWord handle + Stream.stride ≤ extent := by
  unfold lookup visibleOffset at present ⊢
  let slot := Stream.lookup g readWord handle
  let visible := slot ≠ 0 ∧ readWord (slot + kindField) = applicationKind ∧
    reported (readWord (slot + flagsField)) = true
  by_cases h : visible
  · rw [if_pos h]
    exact liveOffset_geometry valid readWord handle h.1
  · rw [if_neg h] at present
    exact (present rfl).elim

end Libp2p.AppStream
