import Reference.QConnBind

open Libp2p
open Libp2p.QConnBind

def main : IO Unit := do
  let mut tested := 0
  for count in [1, 17, 65536] do
    let start := 2016
    let map := start + count * Conn.stride + 8
    let geometry : Conn.Geometry := ⟨start, count⟩
    for index in [0, count / 2, count - 1] do
      let bytes := BitVec.ofNat 64 (index * Conn.stride)
      if quotientWord bytes != BitVec.ofNat 32 index then
        throw (IO.userError s!"QConnBind row mismatch at {count}, {index}")
      for key in [0, count - 1, count, count + 1, 0x80000000, 0xffffffff] do
        for generation in [0, 0x80000000, 0xffffffff] do
          let handle := BitVec.ofNat 64 (generation * 2^32 + key)
          let expected := if key < count then some (map + key * 4, BitVec.ofNat 32 index) else none
          if handleSlot handle != key || mapUpdate geometry map index handle != expected then
            throw (IO.userError s!"QConnBind reference mismatch at {count}, {index}, {key}, {generation}")
          tested := tested + 1
  IO.println s!"QConnBind reference vectors: {tested} cases passed"
