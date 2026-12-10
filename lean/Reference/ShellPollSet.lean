import Reference.ShellPollEvents

namespace Libp2p.ShellPollSet

abbrev Layout := Libp2p.ShellPollEvents.Layout

def socketWidth : Layout → Nat
  | .posix => 4
  | .windows => 8

def baseAddress (layout : Layout) (array index : BitVec 64) : BitVec 64 :=
  array + (index <<< layout.shift)

def eventsAddress (layout : Layout) (base : BitVec 64) : BitVec 64 :=
  base + BitVec.ofNat 64 (socketWidth layout)

def reventsAddress (layout : Layout) (base : BitVec 64) : BitVec 64 :=
  base + BitVec.ofNat 64 layout.reventsOffset

def encodedSocket (layout : Layout) (socket : BitVec 64) : BitVec 64 :=
  match layout with
  | .posix => (socket.setWidth 32).setWidth 64
  | .windows => socket

structure Output where
  status : BitVec 64
  socket : BitVec 64
  events : BitVec 16
  revents : BitVec 16

def reference (layout : Layout) (socket events : BitVec 64) : Output :=
  ⟨0, encodedSocket layout socket, events.setWidth 16, 0⟩

structure ArrayBorrow (layout : Layout) (array index : BitVec 64)
    (accessibleByte ownedByte : BitVec 64 → Prop) : Prop where
  aligned : array.toNat % 8 = 0
  extent : ∃ count : Nat, index.toNat < count ∧ array.toNat + count * layout.stride ≤ 2 ^ 64 ∧
    ∀ i < count * layout.stride, accessibleByte (array + BitVec.ofNat 64 i)
  owned : ∀ i : Fin layout.stride, ownedByte (baseAddress layout array index + BitVec.ofNat 64 i.val)

end Libp2p.ShellPollSet
