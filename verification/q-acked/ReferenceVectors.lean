import Reference.QAcked

open Libp2p

private def vectors : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (0, 2, 1, 1, 100, 20, 80),
  (1, 0, 1, 1, 100, 100, 0),
  (2, 3, 1, 1, 100, 101, 0),
  (3, 1, 1, 1, 9, 0, 9),
  (1, 0, 1, 1, 0, 1, 0),
  (3, 1, 1, 1, 0, 0, 0),
  (2, 1, 2^32-1, 1, 2^64-1, 0, 2^64-1),
  (2, 1, 2^32-1, 1, 2^64-1, 1, 2^64-1 - 1),
  (0, 2, 1, 1, 2^64-1, 2^64-1, 0),
  (0, 2, 1, 1, 2^63, (2^63) - 1, 1),
  (0, 2, 1, 1, (2^63) - 1, 2^63, 0),
  (0, 2, 1, 1, 1, 2^64-1, 0),
  (4, 0, 1, 1, 100, 20, 0),
  (2^32-1, 0, 1, 1, 100, 20, 0),
  (0, 4, 1, 1, 100, 20, 0),
  (0, 2^32-1, 1, 1, 100, 20, 0),
  (0, 2, 0, 1, 100, 20, 0),
  (0, 2, 1, 0, 100, 20, 0)]

def main : IO Unit := do
  unless vectors.length == 18 do throw (IO.userError "incomplete ACK vectors")
  for (key,index,live,same,flight,count,result) in vectors do
    let handle := BitVec.ofNat 64 (0xfedcba9800000000 + key)
    let q : QStreamOf.Lookup :=
      ⟨3568,⟨2048,4⟩,3520,handle,BitVec.ofNat 32 index,BitVec.ofNat 32 live,
        if same == 1 then handle else handle ^^^ 0x100000000#64,
        ⟨⟨by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩⟩
    let hit := key < 4 ∧ index < 4 ∧ live ≠ 0 ∧ same = 1
    let expected := if hit then some (2048 + 368*index + 360,BitVec.ofNat 64 result) else none
    unless QAcked.changedWord q (BitVec.ofNat 64 flight) (BitVec.ofNat 64 count) == expected do
      throw (IO.userError s!"incorrect acknowledgment for {key} {index} {flight} {count}")
  IO.println "REFERENCE PASS 18 acknowledgment cases"
