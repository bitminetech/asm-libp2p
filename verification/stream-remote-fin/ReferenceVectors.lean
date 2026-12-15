import Reference.StreamRemoteFin

open Libp2p.StreamRemoteFin

private def logWrite (xs : List (Word × Word)) (a v : Word) := (a,v)::xs

private def check (k f : Word) (off cnt room n : Nat) : Bool := Id.run do
  let h := 0xa5a5a5a500000000 + word n
  let q : Request := ⟨f,k,off+cnt+room,off,cnt,h⟩
  let fresh := f &&& 64 == 0
  let emit := fresh && k == 3 && f &&& 128 != 0
  let short := emit && room < 24
  let mut expected : List (Word × Word) := []
  if fresh && !short then
    let v := f ||| 64 ||| (if f &&& 16 != 0 then 256 else 0) ||| (if k.toNat < 2 then 8 else 0)
    expected := [(24,v)]
    if emit then
      let p := word (512+off+cnt)
      expected := expected ++ [(p+16,h),(p+8,14),(p,24),(528,word (cnt+24))]
  return status q == (if short then 1 else 0) && reference logWrite 0 512 q [] == expected

def main : IO Unit := do
  let mut n := 0
  for k in [0,1,2,3,4,0x100000003,0xffffffffffffffff] do
    for i in [:64] do
      for room in [0,8,16,23,24,25,64] do
        for j in [:4] do
          let f := word (i*8) + (if j%2 == 1 then 0xfffffffffffffe07 else 0)
          unless check k f (if j ≥ 2 then 48 else 24) (j*16) room n do
            throw (IO.userError s!"remote FIN mismatch at {n}")
          n := n+1
  IO.println s!"remote stream FIN passed {n} cases"
