import Reference.ShellSize

namespace Libp2p.ShellEntry

def fixedBytes : Nat := 136 + 16 * 8

def entries (capacity : Nat) : Nat :=
  fixedBytes + 16 * (4 + 4 + 16 + capacity)

def stride (buffer : Nat) : Nat :=
  32 + 8 * ((buffer + 7) / 8)

def index (handle : BitVec 64) : Nat :=
  handle.toNat % 2 ^ 32

def offset (capacity buffer : Nat) (handle : BitVec 64) : Nat :=
  if index handle < capacity then entries capacity + index handle * stride buffer
  else 0

def reference (params : ShellSize.Params) (handle : BitVec 64) : BitVec 64 × BitVec 64 :=
  (0, BitVec.ofNat 64 (offset params.capacity.toNat params.buffer.toNat handle))

end Libp2p.ShellEntry
