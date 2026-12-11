import Reference.Slot

namespace Libp2p.Handle

open Libp2p.Slot (Table TableKind ValidTable recordOffset)

structure Selection (extent : Nat) where
  table : Table
  index : Nat
  valid : ValidTable extent table
  inside : index < table.count
  indexFits : index < 2^32

def pack (index : Nat) (generation : BitVec 32) : BitVec 64 :=
  generation ++ BitVec.ofNat 32 index

def expected (selection : Selection extent) (generation : BitVec 32) : BitVec 64 :=
  pack ((recordOffset selection.table selection.index - selection.table.start) /
    selection.table.kind.stride) generation

end Libp2p.Handle
