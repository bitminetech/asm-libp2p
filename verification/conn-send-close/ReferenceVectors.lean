import Reference.ConnSendClose

open Libp2p.ConnSendClose

private def logWrite (xs : List (Word × Word)) (a v : Word) := (a,v)::xs

private def check (f : Word) (off cnt room n : Nat) : Bool := Id.run do
  let h := 0xa5a5a5a500000000 + word n
  let q : Request := ⟨f,off+cnt+room,off,cnt,h⟩
  let mut expected : List (Word × Word) := [(8,f ||| 512)]
  if f &&& 1024 == 0 && room ≥ 24 then
    let p := word (512+off+cnt)
    expected := [(8,f &&& 0xfffffffffffffdff),(p+16,h),(p+8,5),(p,24),(528,word (cnt+24))]
  return status q == 0 && reference logWrite 0 512 q [] == expected

def main : IO Unit := do
  let mut n := 0
  for _ in [:7] do
    for i in [:64] do
      for room in [0,8,16,23,24,25,64] do
        for j in [:4] do
          let f := word (i*32) + (if j%2 == 1 then 0xfffffffffffff81f else 0)
          unless check f (if j ≥ 2 then 48 else 24) (j*16) room n do
            throw (IO.userError s!"connection CLOSE mismatch at {n}")
          n := n+1
  IO.println s!"connection CLOSE passed {n} cases"
