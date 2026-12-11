namespace Libp2p.StreamConn

/-- Fixed header and record fields from the pinned State and Stream layouts. -/
def headerSize : Nat := 2008
def connectionStartField : Nat := 1296
def connectionCountField : Nat := 1304
def streamStartField : Nat := 1312
def streamCountField : Nat := 1320
def ownerField : Nat := 8
def streamStride : Nat := 368
def connectionStride : Nat := 1680
def maxStreams : Nat := 1048576
def maxConnections : Nat := 65536

structure Table (extent start count stride limit : Nat) : Prop where
  aligned : start % 8 = 0
  afterHeader : headerSize ≤ start
  countBound : count ≤ limit
  fits : start + count * stride ≤ extent

def slotOffset (start stride index : Nat) : Nat := start + index * stride

theorem streamRecordFits {extent start count index : Nat}
    (table : Table extent start count streamStride maxStreams) (valid : index < count) :
    slotOffset start streamStride index + streamStride ≤ extent := by
  have fits := table.fits
  unfold slotOffset streamStride at fits ⊢
  omega

theorem connectionRecordFits {extent start count index : Nat}
    (table : Table extent start count connectionStride maxConnections) (valid : index < count) :
    slotOffset start connectionStride index + connectionStride ≤ extent := by
  have fits := table.fits
  unfold slotOffset connectionStride at fits ⊢
  omega

theorem ownerInState {extent start count stream : Nat}
    (table : Table extent start count streamStride maxStreams)
    (record : ∃ index < count, stream = slotOffset start streamStride index) :
    stream % 8 = 0 ∧ stream + ownerField + 8 ≤ extent := by
  obtain ⟨index, valid, rfl⟩ := record
  have fits := streamRecordFits table valid
  have align := table.aligned
  unfold slotOffset streamStride at fits ⊢
  unfold ownerField
  omega

theorem connectionAligned {extent start count : Nat}
    (table : Table extent start count connectionStride maxConnections) (index : Nat) :
    slotOffset start connectionStride index % 8 = 0 := by
  have h := table.aligned
  unfold slotOffset connectionStride
  omega

theorem scalarOffset (start index : BitVec 64) :
    start + index * BitVec.ofNat 64 connectionStride =
      BitVec.ofNat 64 (slotOffset start.toNat connectionStride index.toNat) := by
  unfold slotOffset
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Libp2p.StreamConn
