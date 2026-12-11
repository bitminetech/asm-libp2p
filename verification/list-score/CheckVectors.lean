import Reference.ListScore

open Libp2p.ListScore

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the lookup vector file")
  let rows := (← IO.FS.readFile file).splitOn "\n" |>.filter (!·.isEmpty)
  for row in rows do
    let [some index, some peer, some bits] := (row.splitOn " ").map String.toNat?
      | throw (IO.userError s!"malformed vector: {row}")
    let list := (List.replicate (index + 1) (0 : UInt32)).set index (UInt32.ofNat peer)
    let score := BitVec.ofNat 64 bits
    let table := (List.replicate (peer + 1) (0 : BitVec 64)).set peer score
    unless lookup list table index == some score do
      throw (IO.userError s!"reference disagrees on vector: {row}")
  IO.println s!"REFERENCE VECTORS PASS {rows.length}"
