import Reference.OnTopicParams

open Libp2p.OnTopicParams

private def check (len mode : Nat) : Bool := Id.run do
  let bytes := (List.range len).map fun j => UInt8.ofNat (len + j*43)
  let buf := ByteArray.mk (bytes ++ List.replicate (256-len) 0xb7).toArray
  let count := if mode == 0 then 0 else 16
  let hit := if mode == 15 then count-1 else if mode >= 8 then count else mode-1
  let hole := if mode == 14 then count else if mode == 13 then count-1 else mode%9
  let tag := Libp2p.Hash.digest bytes
  if h : len ≤ buf.size then
    let rows := (List.range count).map fun i =>
      let same := i == hit || (i > hit && i%3 == 0)
      let used := same || (i != hole && !(i > hole && i%3 == 1))
      (⟨used,if same then tag else tag ^^^ 1,buf,len,h⟩ : Entry)
    let params := fun i => 0x9000000000000000#64 ^^^ word (len*1701+(38+i)*27+mode)
    let q : Request := ⟨⟨2048+count*456,2048,rows,buf,len,h⟩,params,fun _ => 0x59⟩
    let init := Array.replicate (257+57*count) (0x59#64)
    let actual := reference (fun xs a v => xs.set! (a.toNat/8) v) 0 0 q init
    let want := if hit < count then word hit else if hole < count then word hole else sentinel
    let mut expected := init.set! 0 want
    if hit >= count && hole < count then
      let row := 256+hole*57
      for i in [:57] do expected := expected.set! (row+i) 0
      expected := ((expected.set! row 1).set! (row+2) (word len)).set! (row+3) tag
      for j in [:len] do
        let i := row+4+j/8
        expected := expected.set! i (expected[i]! + (word bytes[j]!.toNat <<< (8*(j%8))))
    if want != sentinel then
      let row := 256+want.toNat*57
      expected := expected.set! (row+1) (if hit < count then 0x5b else 2)
      for i in [:17] do expected := expected.set! (row+40+i) (params i)
    return actual == expected && status q == 0
  else return false

def main : IO Unit := do
  let mut cases := 0
  for len in [:257] do
    for mode in [:16] do
      unless check len mode do throw (IO.userError s!"on-topic-params length {len} mode {mode}")
      cases := cases + 1
  IO.println s!"PASS {cases} on-topic-params cases"
