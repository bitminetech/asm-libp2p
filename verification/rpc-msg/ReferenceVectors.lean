import Reference.RpcMsg

open Libp2p.RpcMsg

private def series (n seed : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (seed+29*i)

private def fieldBytes (k n seed : Nat) : List UInt8 :=
  [UInt8.ofNat (8*k+2)] ++
    (if n < 128 then [UInt8.ofNat n] else [UInt8.ofNat (128+n%128),UInt8.ofNat (n/128)]) ++
    series n seed

private def entry (name : List UInt8) (mode : Nat) : Libp2p.TopicFind.Entry :=
  let bytes := (name.take 256 ++ List.replicate (256-name.length) 0).toArray
  let data : ByteArray := ⟨if mode == 3 then bytes.modify 0 (· ^^^ 1) else bytes⟩
  ⟨true,Libp2p.Hash.digest name + (if mode == 2 then 1 else 0),data,
    min name.length data.size, Nat.min_le_right _ _⟩

private def blank : Libp2p.TopicFind.Entry :=
  ⟨false,0,⟨Array.replicate 256 0⟩,0,Nat.zero_le _⟩

private def put (m : ByteArray) (p : Word) (b : Byte) := m.set! p.toNat (UInt8.ofNat b.toNat)
private def store (m : ByteArray) (p v : Word) : ByteArray := Id.run do
  let mut out := m
  for i in [:8] do
    out := out.set! (p.toNat+i) (UInt8.ofNat (v.toNat >>> (8*i)))
  return out

private def emptyState := ByteArray.mk (Array.replicate 74240 (0 : UInt8))

private def sample (shift n k mode room : Nat) : Bool := Id.run do
  let len := if k == 1 then 0 else if k == 9 then 49 else #[0,1,7,48,49,112,113,241][shift]!
  let prev := if k == 2 then fieldBytes 2 17 0 ++ fieldBytes 4 5 255 else []
  let ext := if k == 3 then fieldBytes 7 3 31 ++ [64,1] else []
  let signed := if 4 ≤ k && k ≤ 7 then fieldBytes (#[1,3,5,6][k-4]!) 3 42 else []
  let data := if k == 1 then [] else fieldBytes 2 len 77
  let extra : List UInt8 := if k == 8 then [0] else if k == 10 then [18,7] else if k == 11 then fieldBytes 4 0 0 else []
  let bytes := prev ++ ext ++ signed ++ data ++ fieldBytes 4 n 0 ++ extra
  let name := series n 0
  let second := entry name (if mode == 1 then 2 else if mode == 2 then 3 else 0)
  let flags : Word := if mode == 3 then 2 else if mode == 6 then 1 else 3
  let gen := if shift == 7 then 0xffffffff else 12
  let head : Word := if mode == 4 then 0x100000004 else word gen
  let heap : Libp2p.HeapAlloc.Request :=
    ⟨8192,16,0,0,fun i => if i == 9 && mode != 5 then some 0 else none,
      fun i => if i == 0 && mode == 8 then some 512 else none⟩
  let size := 56+(n+7)/8*8
  let cap := 40 + (if room == 0 then 0 else if room == 1 then size-1 else if room == 2 then size else size+16)
  let q : Request :=
    ⟨73728,1,2048,0xdeadbeef12345678,5120+shift,bytes,3072,[blank,second],4096,2,
      fun i => if i == 1 then flags else 0,fun _ => 0,if mode == 7 then 0 else 1,
      if k == 9 then 48 else 512,6144,[0x100000003,head],heap,47,cap,24,16⟩
  let active := k != 8 && k < 10 && n > 0 && n ≤ 256 && (mode == 0 || mode ≥ 4)
  let bad := (k ≥ 4 && k ≤ 7) || k == 9
  let give := active && !bad && mode != 4
  let short := give && room < 2
  let mut before := emptyState
  for i in [:512] do before := before.set! (73728+i) 165
  for x in [cap,24,16], i in [:3] do before := store before (word (73728+8*i)) (word x)
  before := store before 6144 0x100000003
  for i in [:12] do before := store before (word (6240+i*8)) (if i == 0 then head else -1)
  for i in [6:17] do before := store before (word (1592+i*8)) (if i == 9 && mode != 5 then 0 else -1)
  before := store before 8192 0x100000009
  before := store before 8200 (if mode == 8 then 512 else -1)
  if mode == 8 then before := store before 8704 0x100000009
  let mut expected := before
  if active && bad && mode != 6 && mode != 7 then expected := store expected 4336 0x3ff0000000000000
  if give && !short && mode != 5 then
    let order := if len ≤ 48 then 6 else if len ≤ 112 then 7 else if len ≤ 240 then 8 else 9
    expected := store expected 1664 (if mode == 8 then 512 else -1)
    if mode == 8 then expected := store expected 8720 (-1)
    for i in [order:9] do
      let upper := 2^i
      expected := store expected (word (1592+8*i)) (word upper)
      expected := store expected (word (8192+upper)) (word (0x100000000+i))
      expected := store expected (word (8200+upper)) (-1)
      expected := store expected (word (8208+upper)) (-1)
    expected := store expected 8192 (word order)
    expected := store expected 1976 (word (2^order))
    for b in series len 77, i in [:len] do expected := expected.set! (8208+i) b
    let next := (gen+1)%2^32
    for x in [0x100000000+next,1,1,8208,len,47,0,0,0,0,0,0], i in [:12] do
      expected := store expected (word (6240+8*i)) (word x)
    expected := store expected 73744 (word (16+size))
    for i in [:size] do expected := expected.set! (73768+i) 0
    for x in [size,16,next*2^32+1,0x1234567800000001,8208,len,n], i in [:7] do
      expected := store expected (word (73768+8*i)) (word x)
    for b in name, i in [:n] do expected := expected.set! (73824+i) b
  return status q == (if short then 1 else 0) && reference .arm64 store put 0 73728 q before == expected

def main : IO Unit := do
  let mut count := 0
  for shift in [:8] do
    for n in [0,1,7,8,9,127,128,255,256,257] do
      for k in [:12] do
        for mode in [:9] do
          for room in [:4] do
            unless sample shift n k mode room do
              throw (IO.userError s!"RpcMsg mismatch {shift} {n} {k} {mode} {room}")
            count := count+1
  IO.println s!"PASS RpcMsg Lean {count} cases"
