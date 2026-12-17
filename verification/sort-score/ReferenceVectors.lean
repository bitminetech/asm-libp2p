import Reference.SortScore

open Libp2p.SortScore

def bits : Array UInt64 :=
  #[
    0x0000000000000000, 0x0000000000000001, 0x000fffffffffffff,
    0x0010000000000000, 0x3ff0000000000000, 0x3ff0000000000001,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000001,
    0x8000000000000000, 0x8000000000000001, 0x800fffffffffffff,
    0x8010000000000000, 0xbff0000000000000, 0xbff0000000000001,
    0xffefffffffffffff, 0xfff0000000000000, 0xfff8000000000001]

def scoreBits (i : Peer) : Word := bits[i.toNat]!.toBitVec

def check (xs : List Peer) : IO Unit := do
  let mut result := #[]
  for x in xs do
    let mut j := result.size
    result := result.push x
    while j > 0 do
      let y := result[j - 1]!
      if Float.ofBits bits[x.toNat]! ≤ Float.ofBits bits[y.toNat]! then break
      result := result.set! j y
      j := j - 1
    result := result.set! j x
  unless sort scoreBits xs == result.toList do
    throw (IO.userError s!"SortScore mismatch for {xs}")

def main : IO Unit := do
  let ids := (List.range bits.size).map (BitVec.ofNat 32)
  let samples := [[], ids.take 1, ids, ids.reverse, ids ++ ids.reverse]
  for xs in samples do check xs
  let mut count := samples.length
  for i in ids do
    for j in ids do
      for k in ids do
        check [i, j, k]
        count := count + 1
  IO.println s!"SortScore Lean reference passed {count} cases"
