import Reference.PeerTopic

open Libp2p.PeerTopic

def writeWord (xs : Array Byte) (a v : Word) : Array Byte :=
  (List.range 8).foldl (fun m i => m.set! (a.toNat+i) ((v >>> (8*i)).truncate 8)) xs

def check (n flag room : Nat) : Bool := Id.run do
  let bytes := (List.range n).map fun j => BitVec.ofNat 8 (j * 31 + n)
  let q : Request := ⟨40+room,32,8,0x87654321,0xfedcba98,word flag,bytes⟩
  let init := Array.replicate 352 (0x5b#8)
  let actual := reference (fun xs a v => xs.set! a.toNat v) writeWord 0 q init
  let total := 40 + (n+7)/8*8
  if room < total then return status q == 1 && actual == init
  let mut expected := writeWord init 16 (word (8+total))
  expected := writeWord expected 40 (word total)
  expected := writeWord expected 48 19
  expected := writeWord expected 56 0xfedcba9887654321
  expected := writeWord expected 64 (word flag)
  expected := writeWord expected 72 (word n)
  for i in [:total-40] do
    expected := expected.set! (80+i) (bytes[i]?.getD 0)
  return status q == 0 && actual == expected

def main : IO Unit := do
  let mut cases := 0
  for n in [:257] do
    for flag in [:2] do
      let size := 40 + (n+7)/8*8
      for room in [0,size-1,size,size+1,304] do
        unless check n flag room do throw (IO.userError s!"peer-topic case {cases}")
        cases := cases + 1
  IO.println s!"PASS {cases} peer-topic cases"
