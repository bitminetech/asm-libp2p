import Lean
import Reference.Shuffle

open Libp2p.Shuffle

def main : IO Unit := do
  let lines := ((include_str "cases.inc").trimAscii.toString.splitOn "\n").toArray
  unless lines.size = 102 do throw <| IO.userError "wrong shuffle vector count"
  for line in lines do
    let v := (((line.drop 2).dropEnd 1).toString.splitOn ",").map String.toNat!
    let n := v[1]!
    let c := v[2]!
    let key : Key := Vector.ofFn fun i => (c+13*i.val*i.val+59*i.val).toUInt8
    let ctr := word (2^64-1-c)
    unless v[0]! + n ≤ 65536 ∧ next ctr n = word (2^64-1-c+(n-1)) do
      throw <| IO.userError s!"shuffle counter mismatch {line}"
    let shuffled := reference key ctr n (BitVec.ofNat 32)
    for j in [:n] do
      unless (shuffled j).toNat = v[j+3]! do
        throw <| IO.userError s!"shuffle permutation mismatch {line} at {j}"
  IO.println s!"PASS Shuffle {lines.size} exact permutations"
