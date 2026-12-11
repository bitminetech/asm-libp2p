import Reference.McArgs

open Libp2p.McArgs

private def check (entries capacity peers stride : Nat) : IO Unit := do
  let index := entries + capacity * stride
  let d := describe entries capacity index (entryStride peers)
  unless d.indexOffset == index && d.slots == capacity + capacity &&
      d.entriesOffset == entries && d.stride == stride do
    throw (IO.userError s!"message-cache reference disagrees at offset {entries}, capacity {capacity}, peer limit {peers}")

def main : IO Unit := do
  for capacity in [1, 2, 127, 128, 255, 256, 65535, 65536, 1048575, 1048576] do
    for entries in [2008, 2016, 4096, 65536, 4294967296, 68719476736] do
      for (peers, stride) in [(1, 88), (31, 88), (32, 88), (33, 96), (64, 96), (65, 104),
                                (32768, 8272), (32769, 8280), (65504, 16456), (65505, 16464), (65535, 16464)] do
        check entries capacity peers stride
  IO.println "REFERENCE VECTORS PASS 660"
