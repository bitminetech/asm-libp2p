import Reference.StreamIndex
import Reference.PeerAt

namespace Libp2p.GossipInReady

abbrev Word := BitVec 64

def streamPeerField : Nat := 56
def peerFlagsField : Nat := 72
def peerInboundField : Nat := 88
def streamCountField : Nat := 1320
def peerCountField : Nat := 1336

def resetNegotiation (flags : Word) : Word :=
  flags &&& ~~~((1#64 <<< 4) ||| (1#64 <<< 5) ||| (1#64 <<< 6))

def status : Word := 0

def address (base : Word) (displacement : Nat) : Word :=
  base + BitVec.ofNat 64 displacement

structure Input where
  state : Word
  query : Word
  read : Word → Word

def Input.bytes (i : Input) : Nat := (i.read i.state).toNat
def Input.streamTable (i : Input) : Word := i.read (address i.state StreamIndex.streamOffsetField)
def Input.streamCount (i : Input) : Nat := (i.read (address i.state streamCountField)).toNat
def Input.peerTable (i : Input) : Word := i.read (address i.state PeerAt.peerOffsetField)
def Input.peerCount (i : Input) : Nat := (i.read (address i.state peerCountField)).toNat
def Input.streamOffset (i : Input) : Word := i.read i.query
def Input.streamIndex (i : Input) : Word :=
  BitVec.ofNat 64 (StreamIndex.slotIndex i.streamTable.toNat i.streamOffset.toNat)
def Input.peerIndex (i : Input) : Word :=
  i.read (address i.state (i.streamOffset.toNat + streamPeerField))
def Input.peerOffset (i : Input) : Nat :=
  PeerAt.slotOffset i.peerTable.toNat i.peerIndex.toNat
def Input.flagsAddress (i : Input) : Word := address i.state (i.peerOffset + peerFlagsField)
def Input.inboundAddress (i : Input) : Word := address i.state (i.peerOffset + peerInboundField)

/-- The ordered record updates. The implementation may use temporary frame storage. -/
def Input.updates (i : Input) : List (Word × Word) :=
  [(i.inboundAddress, i.streamIndex), (i.flagsAddress, resetNegotiation (i.read i.flagsAddress))]

structure Input.Geometry (i : Input) : Prop where
  stateAligned : i.state.toNat % 8 = 0
  queryAligned : i.query.toNat % 8 = 0
  stateSpan : i.state.toNat + i.bytes ≤ 2^64
  querySpan : i.query.toNat + 8 ≤ 2^64
  streams : StreamIndex.Layout i.bytes i.streamTable.toNat i.streamCount
  stream : StreamIndex.RecordOffset i.streamTable.toNat i.streamCount i.streamOffset.toNat
  peers : PeerAt.Layout i.bytes i.peerTable.toNat i.peerCount
  peer : i.peerIndex.toNat < i.peerCount
  tablesDisjoint :
    i.streamTable.toNat + i.streamCount * StreamIndex.streamStride ≤ i.peerTable.toNat ∨
    i.peerTable.toNat + i.peerCount * PeerAt.peerStride ≤ i.streamTable.toNat

theorem streamPeerWithin {i : Input} (g : i.Geometry) :
    i.streamOffset.toNat + streamPeerField + 8 ≤ i.bytes := by
  obtain ⟨index, inside, offset⟩ := g.stream
  calc
    _ = Libp2p.StreamAt.slotOffset i.streamTable.toNat index + (streamPeerField + 8) := by
      rw [offset, Nat.add_assoc]
    _ ≤ Libp2p.StreamAt.slotOffset i.streamTable.toNat index + StreamIndex.streamStride :=
      Nat.add_le_add_left (by decide) _
    _ ≤ i.bytes := StreamAt.recordFits g.streams inside

theorem peerFieldsWithin {i : Input} (g : i.Geometry) :
    i.peerOffset + peerFlagsField + 8 ≤ i.bytes ∧
      i.peerOffset + peerInboundField + 8 ≤ i.bytes := by
  have fits : i.peerOffset + PeerAt.peerStride ≤ i.bytes := PeerAt.recordFits g.peers g.peer
  unfold PeerAt.peerStride at fits
  unfold peerFlagsField peerInboundField
  omega

theorem resetNegotiation_mask (flags : Word) :
    resetNegotiation flags = flags &&& 0xffffffffffffff8f#64 := by
  rfl

end Libp2p.GossipInReady
