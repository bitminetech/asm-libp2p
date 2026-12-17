import Reference.ShellDrop

open Libp2p.ShellDrop Libp2p.ShellConnEvent

def put (m : Array U64) (p x : U64) : Array U64 := m.set! (p.toNat / 8) x

def main : IO Unit := do
  let l : Lease := ⟨123,true,true,true⟩
  for i in [:256] do
    let offset := 3 + (i / 2 % 4)
    let count := i / 8 % 8
    let cursor := offset + count
    let err := if i % 2 = 1 then ~~~(BitVec.ofNat 64 i) else 0#64
    let handle := ~~~(BitVec.ofNat 64 i)
    for success in [false,true] do
      let extent := cursor*8 + i%32 + (if success then 32 else 0)
      let q : Request := ⟨extent,offset*8,count*8,6,handle,err⟩
      let marker := (List.range 32).toArray.map fun j => ~~~(BitVec.ofNat 64 j)
      let m := ((((((marker.set! 0 (word extent)).set! 1 (word (offset*8))).set! 2 (word (count*8))).set! 24
        l.socket).set! 25 handle).set! 26 (word (1 + i%2))).set! 27 (word i)
      let expected := if success then
          (((((((m.set! 2 (word (count*8+32))).set! cursor 32).set! (cursor+1) 6).set! (cursor+2)
            handle).set! (cursor+3) err).set! 24 (-1)).set! 26 0).set! 27 0
        else m
      unless commit put 192 0 q m == expected && status q == (if success then 0 else 1) &&
          released l q == (if success then [123] else []) && (remaining l q).isNone == success do
        throw (IO.userError s!"drop vector {i}, success={success}")
  IO.println "PASS shell-drop reference vectors 512"
