import Reference.RpcSub

open Libp2p.RpcSub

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
  let sub := k%2 == 0
  let prior : List UInt8 :=
    if k == 2 || k == 3 then [8,if sub then 0 else 1] ++ fieldBytes 2 7 193
    else if k == 4 || k == 5 then fieldBytes 1 3 29 ++ [16,2,53,0,0,0,0,57] ++ List.replicate 8 0
    else []
  let name := payload n 0
  let options := if k == 1 then [] else [8,if sub then 7 else 0]
  let bytes := prior ++ options ++ fieldBytes 2 n 0 ++
    [32,UInt8.ofNat (shift%2),24,UInt8.ofNat (shift/2%2),32,0] ++
    match k with
    | 6 => [0]
    | 7 => [18,5]
    | 8 => [128]
    | 9 => [11]
    | 10 => [18,0]
    | 11 => [8,128]
    | _ => []
  let size := (n+47)/8*8
  let cap := 40 + (if room == 0 then 0 else if room == 1 then size-1 else if room == 2 then size else size+16)
  let old := if 1 ≤ mode && mode ≤ 4 then 57+2*(mode-1) else 0
  let options := if shift%4 ≥ 2 then 24 else if shift%2 == 1 then 16 else 0
  let members := old%2 + (if mode == 3 then 1 else 0)
  let flag := if mode == 4 then 1 else 0
  let first := { blank with used := mode == 6 }
  let second := entry name (if mode == 5 || mode == 6 then 2 else if mode == 7 then 3 else 0)
  let q : Request :=
    ⟨6144,1,2048,0xdeadbeef12345678,5120+shift,bytes,3072,[first,second],4096,
      fun i => if i == 1 then ⟨⟨0,1,word flag,word old,47,0,0,0,0,0⟩,word (old/2%2)⟩
        else ⟨⟨0,if mode == 6 then 1 else 0,0,0,47,0,0,0,0,0⟩,0⟩,
      fun i => if i == 1 then word (old/4%2) else 0,
      fun i => if i == 1 then word members else 0,cap,24,16⟩
  let create := mode ≥ 5
  let active := k < 6 && n > 0 && n ≤ 256 && (!create || (sub && mode != 6))
  let give := active && ((old%2 == 1) != sub)
  let short := give && room < 2
  let mut before := Array.replicate 6656 (0 : UInt8)
  for j in [:512] do before := before.set! (6144+j) 165
  for x in [cap,24,16], i in [:3] do before := store before (word (6144+8*i)) (word x)
  let row := 3072+456
  before := store before 3072 (if mode == 6 then 1 else 0)
  before := store before (word row) 1
  before := store before (word (row+8)) (word flag)
  before := store before (word (row+288)) (word (old/2%2))
  before := store before (word (row+296)) (word (old/4%2))
  before := store before (word (row+312)) (word members)
  before := store before (word (4096+3*64)) (word old)
  let actual := reference .arm64 store put 0 6144 q before
  unless status q == (if short then 1 else 0) do return false
  if short || !active then return actual == before
  let row := if create then 3072 else row
  let cell := if create then 4096+2*64 else 4096+3*64
  let mut expected := before
  if give then
    expected := store expected 6160 (word (16+size))
    for i in [:size] do expected := expected.set! (6184+i) 0
    let words := [size,19,0x1234567800000001,if sub then 1 else 0,n]
    for x in words, i in [:5] do expected := store expected (word (6184+8*i)) (word x)
    for b in name, i in [:n] do expected := expected.set! (6224+i) b
    if create then
      expected := store expected (word row) 1
      expected := store expected (word (row+16)) (word n)
      expected := store expected (word (row+24)) (Libp2p.Hash.digest name)
      for b in name, i in [:n] do expected := expected.set! (row+32+i) b
    if sub then expected := store expected (word (row+312)) 1
    else
      expected := store expected (word (row+288)) 0
      expected := store expected (word (row+296)) 0
      expected := store expected (word (row+312)) (word (members-1))
      expected := store expected (word cell) 32
      if flag == 0 && members == 1 then expected := store expected (word row) 0
  if sub then expected := store expected (word cell) (word (old/32*32 + old%8 ||| options ||| 1))
  return actual == expected

def main : IO Unit := do
  let mut count := 0
  for shift in [:8] do
    for n in [0,1,7,8,9,127,128,255,256,257] do
      for k in [:12] do
        for mode in [:8] do
          for room in [:4] do
            unless sample shift n k mode room do
              throw (IO.userError s!"RpcSub mismatch {shift} {n} {k} {mode} {room}")
            count := count+1
  IO.println s!"PASS RpcSub Lean {count} cases"
