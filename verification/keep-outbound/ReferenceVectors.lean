import Reference.KeepOutbound

open Libp2p.Reference.KeepOutbound

private def swapAt (peers : Array Peer) (ij : Nat × Nat) : Array Peer :=
  match peers[ij.1]?, peers[ij.2]? with
  | some a, some b => (peers.setIfInBounds ij.1 b).setIfInBounds ij.2 a
  | _, _ => peers

private theorem swapAt_spec (peers : Array Peer) (ij : Nat × Nat) :
    (swapAt peers ij).toList = exchange peers.toList ij := by
  simp only [swapAt,exchange,Array.getElem?_toList]
  cases peers[ij.1]? <;> cases peers[ij.2]? <;> simp

private def fast (input : Input) :=
  ((exchangePlan input).foldl swapAt input.peers.toArray).toList

private theorem fast_spec (input : Input) : fast input = adjust input := by
  have spec (xs : List (Nat × Nat)) (a : Array Peer) :
      (xs.foldl swapAt a).toList = xs.foldl exchange a.toList := by
    induction xs generalizing a with
    | nil => rfl
    | cons ij xs ih => rw [List.foldl_cons,List.foldl_cons,ih,swapAt_spec]
  simp only [fast,spec,adjust]

private def scan (input : Input) : List Peer := Id.run do
  let mut a := input.peers.toArray
  let mut j := prefixSize input
  let mut total := prefixOutbound input
  for i in [j:a.size] do
    if total ≥ input.quota then break
    if input.outbound a[i]! then
      for _ in [:j] do
        if !input.outbound a[j-1]! then break
        j := j-1
      if j == 0 then break
      j := j-1
      a := swapAt a (j,i)
      total := total+1
  return a.toList

private def check (count kept quota pattern : Nat) (dup : Bool) : IO Unit := do
  let peers := (List.range count).map fun i => BitVec.ofNat 32 (count - (if dup then i/2 else i) - 1)
  let input : Input := ⟨peers,kept,quota,fun v => pattern.testBit (v.toNat % 8)⟩
  unless fast input == scan input do
    throw (IO.userError s!"mismatch {count} {kept} {quota} {pattern} {dup}")

def main : IO Unit := do
  let maxWord := 2^64-1
  let limits := [0,1,7,8,9,maxWord]
  for pattern in [0:256] do
    for kept in limits do
      for quota in limits do
        check 8 kept quota pattern false
        check 8 kept quota pattern true
  check 0 maxWord maxWord 0 false
  check 65535 32768 32768 0x99 false
  check 65535 32768 maxWord 0x5a true
  check 65535 maxWord maxWord 0xff false
  IO.println "REFERENCE PASS 18436 outbound retention vectors"
