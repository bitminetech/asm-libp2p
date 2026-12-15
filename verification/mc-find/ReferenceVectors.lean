import Reference.McFind

open Libp2p.IdxFind

private def check (len mode : Nat) : Bool := Id.run do
  let stride := Libp2p.McArgs.entryStride (if mode == 255 then 65535 else mode * 257 + 1)
  let n := mode % 65
  let target := if mode % 4 == 0 then n else if mode % 4 == 1 && n != 0 then n - 1 else n / 2
  let bytes := (List.range len).map fun j => UInt8.ofNat (mode + j * 43)
  let buffer := ByteArray.mk (bytes ++ List.replicate (32-len) 0).toArray
  let mut rows := []
  for i in [:n] do
    let row := (mode + i * 23) % 64
    let mut count := len
    let mut data := ByteArray.mk (bytes ++ List.replicate (32-len) 0x7e).toArray
    if i < target then
      if len == 0 || i % 3 == 0 then count := (len + 1) % 33
      else
        let j := (i + mode) % len
        data := data.set! j (data[j]! ^^^ 1)
    if h : count ≤ data.size then
      rows := (⟨row,data,count,h⟩ : Entry) :: rows
    else return false
  if h : len ≤ buffer.size then
    let index := 2048 + 64 * stride
    let q : Request := ⟨index + 512,index,128,2048,stride,rows.reverse,buffer,len,h⟩
    return Libp2p.McFind.reference q == (if target == n then 0 else BitVec.ofNat 64 (2048 + ((mode + target * 23) % 64) * stride))
  else return false

def main : IO Unit := do
  let mut cases := 0
  for len in [:33] do
    for mode in [:256] do
      unless check len mode do
        throw <| IO.userError s!"message cache lookup mismatch length {len} mode {mode}"
      cases := cases + 1
  IO.println s!"message cache lookup passed {cases} cases"
