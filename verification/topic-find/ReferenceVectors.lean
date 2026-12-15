import Reference.TopicFind

open Libp2p.TopicFind

private def check (len mode : Nat) : Bool := Id.run do
  let n := if mode == 0 then 0 else if mode == 15 && len == 256 then 4096 else 16
  let target := if mode == 15 then n - 1 else mode
  let bytes := (List.range len).map fun j => UInt8.ofNat (len + j * 43)
  let buffer := ByteArray.mk (bytes ++ List.replicate (256-len) 0x7e).toArray
  let key := Libp2p.Hash.digest bytes
  let mut rows := []
  for i in [:n] do
    let used := if i >= target then mode != 14 else i % 4 != 0
    let mut tag := key
    let mut raw := len
    let mut data := ByteArray.mk (bytes ++ List.replicate (256-len) 0xb7).toArray
    if i < target && used then
      if i % 4 == 1 then tag := tag ^^^ (1#64 <<< ((len + mode) % 64))
      else if i % 4 == 2 then raw := if len == 256 then 255 else 256
      else if len != 0 then
        let j := (len + mode + i) % len
        data := data.set! j (data[j]! ^^^ 1)
      else tag := tag ^^^ 1
    if h : raw ≤ data.size then
      rows := (⟨used,tag,data,raw,h⟩ : Entry) :: rows
    else return false
  if h : len ≤ buffer.size then
    let q : Request := ⟨2048 + n*456,2048,rows.reverse,buffer,len,h⟩
    return reference q == (if mode == 0 || mode == 14 then sentinel else BitVec.ofNat 64 target)
  else return false

def main : IO Unit := do
  let mut cases := 0
  for len in [:257] do
    for mode in [:16] do
      unless check len mode do
        throw <| IO.userError s!"topic lookup mismatch length {len} mode {mode}"
      cases := cases + 1
  IO.println s!"topic lookup passed {cases} cases"
