import Reference.IdLess

open Libp2p.IdLess

private def cases : List (List UInt8 × List UInt8 × Bool) :=
  [([], [], false), ([], [0xff], true), ([0xff], [], false),
   ([0x80], [0x7f], false), ([0x7f], [0x80], true),
   ([0xff, 0], [0xff], false), ([0xff], [0xff, 0], true),
   ([0, 0xff, 0], [0, 0xff, 0], false),
   (List.replicate 48 0, List.replicate 48 0, false),
   (List.replicate 47 0xff, List.replicate 48 0xff, true),
   (List.replicate 47 0xff ++ [0x7f], List.replicate 47 0xff ++ [0x80], true)]

def main : IO Unit := do
  for (left, right, expected) in cases do
    unless less left right == expected do
      throw (IO.userError s!"IdLess reference mismatch {left} {right}")
  IO.println s!"IdLess reference vectors: {cases.length} comparisons passed"
