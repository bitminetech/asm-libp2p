import Lean

namespace Libp2p.EventRoom

/- Independently pinned asm-libp2p layout and sizing requirements:
   include/libp2p.inc, include/state.inc and docs/reference/node.md. -/

def stateFixed : Nat := 2008
def peerCountField : Nat := 1336
def quicEventOffsetField : Nat := 1504
def peerStride : Nat := 184
def maximumPeers : Nat := 65535
def receiveMax : Nat := 65536
def datagramMax : Nat := 65535
def byteListHeader : Nat := 24
def quicEventCapacity : Nat := 262144
def partialBase : Nat := 32 + 256
def deferred : Nat := 2^64 - 1

structure Input where
  kind : Nat
  size : Nat
  received : Nat
  peers : Nat
  quicSize : Nat
  quicUsed : Nat

/-- A checked event lies within an independently declared event-list span.
The two variable-size kinds used here retain their fixed header and payload bounds. -/
structure EventFits (extent : Nat) (input : Input) : Prop where
  header : 16 ≤ input.size
  inside : input.size ≤ extent
  aligned : input.size % 8 = 0
  received : input.kind = 4 → 32 + input.received ≤ input.size ∧ input.received ≤ receiveMax
  datagram : input.kind = 24 → 64 ≤ input.size ∧ input.size ≤ 64 + datagramMax + 1

/-- The peer array is one of the parts of the original State buffer. -/
structure PeerTable (stateSize start count : Nat) : Prop where
  afterHeader : stateFixed ≤ start
  aligned : start % 8 = 0
  countBound : count ≤ maximumPeers
  fits : start + count * peerStride ≤ stateSize

/-- The initialized QUIC ByteList's storage is part of the original State and
its used byte count is bounded by its own payload capacity. -/
structure QuicEvents (stateSize start size used : Nat) : Prop where
  afterHeader : stateFixed ≤ start
  aligned : start % 8 = 0
  allocation : size = byteListHeader + quicEventCapacity
  fits : start + size ≤ stateSize
  usedBound : used ≤ quicEventCapacity
  usedAligned : used % 8 = 0

structure Valid (extent stateSize peerStart quicStart : Nat) (input : Input) : Prop where
  event : EventFits extent input
  fixed : stateFixed ≤ stateSize
  peers : input.kind = 21 → PeerTable stateSize peerStart input.peers
  quic : input.kind = 24 → QuicEvents stateSize quicStart input.quicSize input.quicUsed

def bytesNeeded (i : Input) : Nat :=
  match i.kind with
  | 4 => 64 + 16 * i.received
  | 3 | 6 | 8 => 16384
  | 21 => partialBase + 16 * i.peers
  | 24 => if i.quicUsed + i.size ≤ quicEventCapacity then 0 else deferred
  | _ => 1024

theorem PeerTable.footprint {stateSize start count : Nat} (h : PeerTable stateSize start count) :
    peerCountField + 8 ≤ stateSize ∧ count * peerStride ≤ stateSize - start := by
  have f := h.fits
  have head := h.afterHeader
  unfold stateFixed at head
  unfold peerCountField
  omega

theorem QuicEvents.free_room {stateSize start size used : Nat}
    (h : QuicEvents stateSize start size used) (eventSize : Nat) :
    used + eventSize ≤ quicEventCapacity ↔ eventSize ≤ size - byteListHeader - used := by
  rw [h.allocation, Nat.add_sub_cancel_left]
  have bound := h.usedBound
  omega

theorem QuicEvents.reads_fit {stateSize start size used : Nat}
    (h : QuicEvents stateSize start size used) :
    quicEventOffsetField + 8 ≤ stateSize ∧ start + byteListHeader ≤ stateSize := by
  have fit := h.fits
  rw [h.allocation] at fit
  have begin := h.afterHeader
  unfold stateFixed at begin
  unfold quicEventOffsetField
  omega

theorem Valid.resultFits {extent stateSize peerStart quicStart : Nat} {input : Input}
    (valid : Valid extent stateSize peerStart quicStart input) :
    bytesNeeded input < 2^64 := by
  unfold bytesNeeded
  split
  · have b := (valid.event.received ‹input.kind = 4›).2
    unfold receiveMax at b
    omega
  · decide
  · decide
  · decide
  · have b := (valid.peers ‹input.kind = 21›).countBound
    unfold maximumPeers at b
    unfold partialBase
    omega
  · split <;> decide
  · decide

theorem datagramFits {events : QuicEvents stateSize start i.quicSize i.quicUsed}
    (kind : i.kind = 24) :
    (if i.size ≤ i.quicSize - byteListHeader - i.quicUsed then 0 else deferred) =
      bytesNeeded i := by
  simp only [bytesNeeded, kind]
  by_cases fits : i.quicUsed + i.size ≤ quicEventCapacity
  · simp [fits, (events.free_room i.size).mp fits]
  · have notFits : ¬ i.size ≤ i.quicSize - byteListHeader - i.quicUsed :=
      fun enough => fits ((events.free_room i.size).mpr enough)
    rw [if_neg notFits, if_neg fits]

theorem emptyRoomDefers {i : Input} (kind : i.kind = 24)
    (used : i.quicUsed = quicEventCapacity) (positive : 0 < i.size) :
    bytesNeeded i = deferred := by
  have full : ¬ i.quicUsed + i.size ≤ quicEventCapacity := by omega
  simp [bytesNeeded, kind, full]

end Libp2p.EventRoom
