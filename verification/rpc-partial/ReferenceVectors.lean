import Reference.RpcPartial

open Libp2p.RpcPartial

private def payload (n seed : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (seed+29*i)

private def fieldBytes (k n seed : Nat) : List UInt8 :=
  [UInt8.ofNat (8*k+2)] ++
    (if n < 128 then [UInt8.ofNat n] else [UInt8.ofNat (128+n%128),UInt8.ofNat (n/128)]) ++
    payload n seed

private def entry (name : List UInt8) (mode : Nat) : Libp2p.TopicFind.Entry :=
  let bytes := (name.take 256 ++ List.replicate (256-name.length) 0).toArray
  let data : ByteArray := ⟨if mode == 3 then bytes.modify 0 (· ^^^ 1) else bytes⟩
  ⟨true,Libp2p.Hash.digest name + (if mode == 2 then 1 else 0),data,
    min name.length data.size, Nat.min_le_right _ _⟩

private def blank : Libp2p.TopicFind.Entry :=
  ⟨false,0,⟨Array.replicate 256 0⟩,0,Nat.zero_le _⟩

private def put (m : Array UInt8) (p : Word) (b : Byte) := m.set! p.toNat (UInt8.ofNat b.toNat)
private def store (m : Array UInt8) (p v : Word) : Array UInt8 := Id.run do
  let mut out := m
  for i in [:8] do
    out := out.set! (p.toNat+i) (UInt8.ofNat (v.toNat >>> (8*i)))
  return out

private def sample (shift n k mode room : Nat) : Bool := Id.run do
  let prior : List UInt8 :=
    if k == 3 then fieldBytes 1 9 34 ++ fieldBytes 2 2 25 ++ fieldBytes 3 4 7 ++ fieldBytes 4 3 19
    else if k == 4 then [8,128,1] ++ fieldBytes 5 7 1 ++ [13,0,0,0,0,17] ++ List.replicate 8 0
    else []
  let groupLen := if k == 5 then 0 else 3
  let group := prior.length+2
  let pre := prior ++ if k == 6 then [] else fieldBytes 2 groupLen 21
  let names := pre ++ if k == 7 then [] else fieldBytes 1 n 0
  let rawMsg := if k == 8 || k == 10 then 0 else 5
  let msgLen := if k == 15 || mode != 0 then 0 else rawMsg
  let metaLen := if k == 9 || k == 10 then 0 else 2
  let msgs := names ++ fieldBytes 3 rawMsg 32
  let bytes := msgs ++ fieldBytes 4 metaLen 64 ++
    match k with
    | 11 => [0]
    | 12 => [10,6]
    | 13 => [128]
    | 14 => [11]
    | 15 => fieldBytes 3 0 2
    | _ => []
  let start := 5120+shift
  let size := (n+95)/8*8
  let cap := 40 + (if room == 0 then 0 else if room == 1 then size-1 else if room == 2 then size else size+16)
  let name := payload n 0
  let q : Request :=
    ⟨6144,1,2048,0xdeadbeef12345678,if k == 1 then 0 else 1,if k == 2 then 63 else 127,
      start,bytes,3072,[blank,entry name mode],4096,
      fun i => if i == 1 && mode != 1 then 4 else 0,
      fun i => if i == 1 then word (7+8*(shift%4)) else 0,cap,24,16⟩
  let give := k != 1 && k != 2 && k != 6 && k != 7 && (k < 11 || k == 15) &&
    n > 0 && n ≤ 256 && (msgLen != 0 || metaLen != 0)
  let short := give && room < 2
  let before := store (store (store (store (Array.replicate 520 165) 0 (word cap)) 8 24) 16 16) 512 (-1)
  let actual := reference store put 0 512 q before
  unless status q == (if short then 1 else 0) do return false
  if short then return actual == before
  if !give then return actual == store before 512 0
  let mut expected := store (store before 512 1) 16 (word (16+size))
  for i in [:size] do expected := expected.set! (40+i) 0
  let words := [size,20,0x1234567800000001,if mode < 2 then shift%4 else 0,n,
    start+group,groupLen,if metaLen == 0 then 0 else start+msgs.length+2,metaLen,
    if msgLen == 0 then 0 else start+names.length+2,msgLen]
  for w in words, i in [:11] do expected := store expected (word (40+8*i)) (word w)
  for b in name, i in [:n] do expected := expected.set! (128+i) b
  return actual == expected

def main : IO Unit := do
  let mut count := 0
  for shift in [:8] do
    for n in [0,1,7,8,9,127,128,255,256,257] do
      for k in [:16] do
        for mode in [:4] do
          for room in [:4] do
            unless sample shift n k mode room do
              throw (IO.userError s!"RpcPartial mismatch {shift} {n} {k} {mode} {room}")
            count := count+1
  IO.println s!"PASS RpcPartial Lean {count} cases"
