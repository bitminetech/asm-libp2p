import Reference.OnConnected

open Libp2p.OnConnected

private abbrev Log := List (Word × Word × Nat)
private def put (xs : Log) (a v : Word) : Log := (a,v,8)::xs
private def store (xs : Log) (a : Word) (v : Byte) : Log := (a,v.setWidth 64,1)::xs

private def check (n m i : Nat) : Bool := Id.run do
  let gen : Word := if i ≥ 2 then 0xffffffff else 42
  let ix := if m == 1 then 2 else if m == 2 then 0xffffffff else i%2
  let flags : Word := (if m == 5 then 1024 else 0) + (if i%2 == 1 then 16 else 0) +
    (if i ≥ 2 then 0xf00d000000000002 else 0)
  let old := (if m == 3 then gen-1 else gen) ||| (if m == 4 then 3 <<< 32 else 1 <<< 32)
  let q : Request := ⟨(gen <<< 32) ||| word ix,⟨2008,2⟩,old,flags,n⟩
  let actual := reference put store 0 q []
  if m != 0 then return status q == 0 && actual == []
  if n > 740 then return status q == 1 && actual == []
  let p := word (2008+(i%2)*1680)
  let bytes := [19] ++ "/multistream/1.0.0\n".toUTF8.data.toList ++ [7] ++ "/noise\n".toUTF8.data.toList
  let mut expected : Log := [(p+1624,word (n+28),8),(p+152,word (n+28),8),
    (p+8,flags ||| 16,8),(p,gen ||| (3 <<< 32),8)]
  for (v,j) in bytes.zipIdx do
    expected := (p+word (160+n+j),word v.toNat,1)::expected
  return status q == 0 && actual == expected

def main : IO Unit := do
  let mut cases := 0
  for n in [:769] do
    for m in [:6] do
      for i in [:4] do
        unless check n m i do
          throw (IO.userError s!"connected mismatch at {n}/{m}/{i}")
        cases := cases+1
  IO.println s!"connected passed {cases} cases"
