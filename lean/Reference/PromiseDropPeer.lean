namespace Libp2p.PromiseDropPeer

abbrev Word := BitVec 64

def headerOffset : Nat := 1440
def stateFixedBytes : Nat := 2008
def capacity : Nat := 1024
def recordBytes : Nat := 56
def peerBytes : Nat := 8
def vacant : Word := BitVec.allOnes 64
def status : Word := 0

def afterDeparture (departed recorded : Word) : Word :=
  if recorded = departed then vacant else recorded

def updated (departed : Word) (peers : List Word) : List Word :=
  peers.map (afterDeparture departed)

theorem updated_cons (departed current : Word) (later : List Word) :
    updated departed (current :: later) = afterDeparture departed current :: updated departed later :=
  rfl

structure Geometry (state query : Word) (bytes offset : Nat) : Prop where
  stateAligned : state.toNat % 8 = 0
  queryAligned : query.toNat % 8 = 0
  tableAligned : offset % 8 = 0
  tableAfterHeader : stateFixedBytes ≤ offset
  tableFits : offset + capacity * recordBytes ≤ bytes
  stateSpan : state.toNat + bytes ≤ 2^64
  querySpan : query.toNat + peerBytes ≤ 2^64

def record (table : Word) (row : Nat) : Word :=
  table + BitVec.ofNat 64 (row * recordBytes)

theorem record_succ (table : Word) (row : Nat) :
    record table (row + 1) = record table row + 56#64 := by
  simp [record, recordBytes, Nat.add_mul, BitVec.ofNat_add, BitVec.add_assoc]

theorem peer_field_fits {state query : Word} {bytes offset row : Nat}
    (geometry : Geometry state query bytes offset) (bound : row < capacity) :
    offset + row * recordBytes + peerBytes ≤ bytes := by
  have table := geometry.tableFits
  unfold capacity recordBytes peerBytes at *
  omega

theorem separated_fields {left right : Nat} (ordered : left < right) :
    left * recordBytes + peerBytes ≤ right * recordBytes := by
  unfold recordBytes peerBytes
  omega

theorem header_before_records {state query : Word} {bytes offset : Nat}
    (geometry : Geometry state query bytes offset) :
    headerOffset + 8 ≤ offset := by
  have before := geometry.tableAfterHeader
  unfold headerOffset stateFixedBytes at *
  omega

end Libp2p.PromiseDropPeer
