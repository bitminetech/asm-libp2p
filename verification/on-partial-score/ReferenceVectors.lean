import Reference.OnPartialScore

open Libp2p Libp2p.OnPartialScore

def check (slot mode hit len verdict member capped : Nat) (size : len ≤ 256) : Bool :=
  let name := (List.range 256).map fun i => UInt8.ofNat (i * 43)
  let data := ByteArray.mk name.toArray
  have fits : len ≤ data.size := by simpa [data,name,ByteArray.size] using size
  let digest := Hash.digest (name.take len)
  let rows := (List.range 3).map fun i =>
    let tag := if i == hit || (hit == 0 && i == 2) then digest else digest ^^^ 1
    (⟨i != 1,tag,data,len,fits⟩ : TopicFind.Entry)
  let key : TopicFind.Request := ⟨4192,2432,rows,data,len,fits⟩
  let handle := word (0xffffffff * 2^32 + if slot == 4 then 0xffffffff else if slot == 3 then 2 else 1)
  let header : Word := if slot == 1 then 0x1fffffffe else if slot == 2 then 0x2ffffffff else 0x1ffffffff
  let cap : Word := if capped == 1 then 0x3fe0000000000000 else 0x4000000000000000
  let q : Request := ⟨⟨2048,2⟩,fun p => if p == 2232 then header else 0,handle,key,word verdict,3808,
    if mode == 0 then 0 else 1,1,if mode == 1 then 1 else 2,if member == 0 then 1 else 3,0,cap,0,
    0x4000000000000000,0⟩
  let cell := 3808 + (3+hit)*64
  let one : Word := 0x3ff0000000000000
  let first := (word (cell+24),if capped == 1 then cap else one)
  let edits := if slot != 0 || mode != 2 || (hit != 0 && hit != 2) then []
    else if verdict == 2 then [(word (cell+48),one)]
    else if member == 1 then [(word (cell+32),one),first] else [first]
  let write := fun (m : List (Word × Word)) a x => (a,x)::m
  [BehaviourPenalty.Profile.arm64,.x86_64,.riscv64].all fun p => reference p write 0 q [] == edits

def main : IO Unit := do
  let mut n := 0
  for slot in [:5] do
    for mode in [:3] do
      for hit in [:4] do
        for len in [0,1,7,256] do
          for verdict in [1,2] do
            for member in [:2] do
              for capped in [:2] do
                if h : len ≤ 256 then
                  unless check slot mode hit len verdict member capped h do
                    throw (IO.userError s!"failed case {n}")
                  n := n + 1
  unless n == 1920 do throw (IO.userError "incomplete cases")
  IO.println s!"on-partial-score reference: {n} cases passed"
