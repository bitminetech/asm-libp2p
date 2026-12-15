import Reference.QFin

open Libp2p.QFin

private def logWrite (xs : List (Word × Word)) (a v : Word) := (a,v)::xs

private def layout : Libp2p.QStreamBind.Layout 2752 ⟨2008,2⟩ 2744 :=
  ⟨⟨by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩

private def check (k f : Word) (off cnt room row mode : Nat) : Bool := Id.run do
  let gen : Word := if row < 2 then 42 else 0xffffffff
  let slot := row%2
  let h := (gen <<< 32) ||| word slot
  let key := if mode == 1 then 2 else if mode == 2 then 0xffffffff else 1-slot
  let id := 0xcafebeef00000000 ||| word key
  let ix := if mode == 3 then 2 else if mode == 4 then 0xffffffff else slot
  let header := gen ||| (if mode == 5 then 0 else 1 <<< 32)
  let q : Request := ⟨id,2752,⟨2008,2⟩,2744,layout,BitVec.ofNat 32 ix,header,
    if mode == 6 then id ^^^ (1 <<< 32) else id,f,k,off+cnt+room,off,cnt⟩
  if mode != 0 then return status q == 0 && reference logWrite 0 4096 q [] == []
  let fresh := f &&& 64 == 0
  let emit := fresh && k == 3 && f &&& 128 != 0
  let short := emit && room < 24
  let mut expected : List (Word × Word) := []
  if fresh && !short then
    let v := f ||| 64 ||| (if f &&& 16 != 0 then 256 else 0) ||| (if k.toNat < 2 then 8 else 0)
    expected := [(word (2008+slot*368+24),v)]
    if emit then
      let p := word (4096+off+cnt)
      expected := expected ++ [(p+16,h),(p+8,14),(p,24),(4112,word (cnt+24))]
  return status q == (if short then 1 else 0) && reference logWrite 0 4096 q [] == expected

def main : IO Unit := do
  let mut n := 0
  for mode in [:7] do
    for k in [0,1,2,3,4,0x100000003,0xffffffffffffffff] do
      for i in [:64] do
        for room in [0,8,16,23,24,25,64] do
          for j in [:4] do
            let f := word (i*8) + (if j%2 == 1 then 0xfffffffffffffe07 else 0)
            unless check k f (if j ≥ 2 then 48 else 24) (j*16) room j mode do
              throw (IO.userError s!"QUIC FIN mismatch at {n}")
            n := n+1
  IO.println s!"QUIC FIN passed {n} cases"
