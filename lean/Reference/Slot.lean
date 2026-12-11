import Init.Data.BitVec

namespace Libp2p.Slot

inductive TableKind
  | connection | stream | peer | pending
  deriving DecidableEq

def TableKind.stride : TableKind → Nat
  | .connection => 1680
  | .stream => 368
  | .peer => 184
  | .pending => 96

def TableKind.nodeField : TableKind → Nat
  | .connection => 1296
  | .stream => 1312
  | .peer => 1328
  | .pending => 1424

structure Table where
  kind : TableKind
  start : Nat
  count : Nat

/-- The state allocation independently supplies the extent. Its table
    descriptors are established at initialization and stable until return. -/
structure ValidTable (extent : Nat) (table : Table) : Prop where
  fixed : 2008 ≤ table.start
  aligned : table.start % 8 = 0
  fits : table.start + table.count * table.kind.stride ≤ extent
  representable : extent < 2^64

def low32 (word : BitVec 64) : BitVec 64 := (word.setWidth 32).setWidth 64
def high32 (word : BitVec 64) : BitVec 64 := word >>> 32

def Handle.index (handle : BitVec 64) : Nat := handle.toNat % 2^32
def Handle.generation (handle : BitVec 64) : Nat := handle.toNat / 2^32

def Header.generation (header : BitVec 64) : Nat := header.toNat % 2^32
def Header.live (header : BitVec 64) : Nat := header.toNat / 2^32

def recordOffset (table : Table) (index : Nat) : Nat :=
  table.start + index * table.kind.stride

def lookup (table : Table) (readHeader : Nat → BitVec 64) (handle : BitVec 64) : Nat :=
  if Handle.index handle < table.count then
    let offset := recordOffset table (Handle.index handle)
    let header := readHeader offset
    if Header.generation header = Handle.generation handle ∧ Header.live header ≠ 0
    then offset else 0
  else 0

def offsetWord (table : Table) (handle : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 table.start + low32 handle * BitVec.ofNat 64 table.kind.stride

def countWord (table : Table) : BitVec 64 := BitVec.ofNat 64 table.count

abbrev isLive (header handle : BitVec 64) : Prop :=
  low32 header = high32 handle ∧ high32 header ≠ 0

end Libp2p.Slot
