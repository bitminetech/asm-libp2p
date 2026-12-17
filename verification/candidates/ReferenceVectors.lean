import Reference.Candidates

open Libp2p.Candidates

def bits : Array UInt64 :=
  #[
    0x0000000000000000, 0x0000000000000001, 0x000fffffffffffff,
    0x0010000000000000, 0x3ff0000000000000, 0x3ff0000000000001,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000001,
    0x8000000000000000, 0x8000000000000001, 0x800fffffffffffff,
    0x8010000000000000, 0xbff0000000000000, 0xbff0000000000001,
    0xffefffffffffffff, 0xfff0000000000000, 0xfff8000000000001]

def row (i : Nat) : Row :=
  let k := i + 1 - bits.size
  ⟨if k = 1 then 0 else if k = 2 then -1 else 1,
   if k = 3 then 1 else if k = 4 then 2 else 3,
   if k = 5 then -1 else 0,
   bits[i % bits.size]!.toBitVec,
   if k = 6 then 2 else if k = 7 then 1 else if k = 8 then 255 else 3,
   if k = 9 then -1 else if k = 10 then 0 else 7⟩

def check (q : Request) : IO Unit := do
  let mut want := #[]
  for i in [:q.count] do
    let r := q.rows i
    if r.state != 1 || !r.flags.getLsbD 1 || r.stream == -1 then continue
    if q.need.getLsbD 9 && !r.flags.getLsbD 0 then continue
    let required := q.need.toNat % 256 ||| 1
    if r.membership.toNat &&& required != required then continue
    if r.membership.toNat &&& (q.refuse.toNat % 256) != 0 then continue
    if q.refuse.getLsbD 8 && r.backoff.toNat > q.now.toNat then continue
    if Float.ofBits (UInt64.ofNat r.score.toNat) < Float.ofBits (UInt64.ofNat q.floor.toNat) then continue
    want := want.push (BitVec.ofNat 32 i)
  unless reference q == want.toList do
    throw (IO.userError s!"Candidates mismatch at floor {q.floor} and masks {q.need}, {q.refuse}")

def main : IO Unit := do
  check ⟨0,64,0,0,0,0,row⟩
  check ⟨1,64,0,0,0,0,row⟩
  let mut count := 2
  for floor in bits do
    for need in [0,2,128,512,514,-1] do
      for refuse in [0,1,4,256,260] do
        for now in [6,7,8,-1] do
          for stride in [64,128,192] do
            check ⟨bits.size+10,stride,need,refuse,floor.toBitVec,now,row⟩
            count := count + 1
  IO.println s!"Candidates Lean reference passed {count} cases"
