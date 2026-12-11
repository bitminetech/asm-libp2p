import Reference.Handle

namespace Libp2p.Handle

open Libp2p.Slot (TableKind)

def scale : TableKind → Nat
  | .connection => 0x1b1fb1fb2
  | .stream => 0x1d37a6f4e
  | .peer => 0x3a6f4de9c
  | .pending => 0xaaaaaaab

def scaled (offset start factor : BitVec 64) : BitVec 64 :=
  (offset - start) * factor

def machineValue (product header : BitVec 64) : BitVec 64 :=
  ((product.extractLsb' 5 32).setWidth 64) ||| (header <<< 32)

end Libp2p.Handle
