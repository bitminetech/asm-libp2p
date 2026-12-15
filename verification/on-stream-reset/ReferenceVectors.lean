import Reference.OnStreamReset

open Libp2p
open Libp2p.HeapFree
private def logWrite (m : List Edit) (a x : Word) := (a.toNat,x)::m
private def recordArg (m : List Edit) (x : Word) := (0,x)::m

private def check (table : Libp2p.Stream.Geometry) (offset header kind flags handle expected : Nat) : IO Unit := do
  let readWord := fun i => BitVec.ofNat 64 (if i = offset then header else
      if i = offset + 24 then flags else if i = offset + 32 then kind else 0)
  let q : OnStreamClose.Request := ⟨table.start + 368*table.count+64,table,BitVec.ofNat 64 handle,readWord⟩
  let heap : HeapFree.Request := ⟨q.extent-64,6,64,none,fun _ => 6,fun _ => none,fun _ => none,fun _ => none⟩
  let req : OnStreamReset.Request := ⟨q,⟨heap,[],offset,word flags⟩⟩
  let writes : List Edit := if expected = 0 then [] else
    [(offset+96,-1),(offset+104,0),(offset+24,word ((flags ||| 32) &&& (2^64-129)))]
  unless OnStreamReset.selected req = expected ∧
      (OnStreamReset.reference logWrite recordArg 0 req []).reverse = writes do
    throw (IO.userError s!"unexpected stream reset for handle {handle}")

private def write (m : Array Word) (a x : Word) := m.set! (a.toNat/8) x
private def read (m : Array Word) (a : Nat) := m[a/8]!
private def linkAt (m : Array Word) (a : Nat) : Option Nat :=
  let x := read m a
  if x == -1 then none else some x.toNat

private def fullChain (k d : Nat) : Bool := Id.run do
  let size := 2^k
  let n := 65536/size
  let pos := fun i => (i ^^^ (d % n))*size
  let mut arena : Array Word := Array.replicate 8704 0
  arena := write arena 0 69632
  arena := write arena 1312 2048
  arena := write arena 1320 1
  for j in [:48] do arena := write arena (1592+8*j) (-1)
  arena := write arena 2048 0x100000005
  arena := write arena 2072 (-1)
  arena := write arena 2080 3
  arena := write arena 1464 4096
  arena := write arena 1472 65536
  arena := write arena 1976 65536
  arena := write arena 2136 (word (4096+pos 0+16))
  arena := write arena 2144 (word (4096+pos (n-1)+16))
  arena := write arena 2152 (word (n*(size-32)))
  for i in [:n] do
    arena := write arena (word (4096+pos i)) (word k)
    arena := write arena (word (4096+pos i+16)) (if i+1 == n then -1 else word (4096+pos (i+1)+16))
  let mut nodes := []
  let mut m := arena
  for i in [:n] do
    let snapshot := m
    let q : Request := ⟨4096,16,(read snapshot 1976).toNat,some ⟨pos i,k⟩,
      fun x => read snapshot (4096+x),fun x => linkAt snapshot (4096+x+8),
      fun x => linkAt snapshot (4096+x+16),fun j => linkAt snapshot (1592+8*j)⟩
    if read m 2136 != q.offset then return false
    nodes := q :: nodes
    m := write m 2136 (read m (4096+pos i+16))
    m := expected write 0 q m
  let some h := nodes.head? | return false
  let req : Libp2p.StreamReset.Request := ⟨h,nodes.reverse,2048,-1⟩
  m := write (write (write m 2144 (-1)) 2152 0) 2072 (-129)
  let row : OnStreamClose.Request := ⟨69632,⟨2048,1⟩,5 <<< 32,read arena⟩
  let out := OnStreamReset.reference write (fun z _ => z) 0 ⟨row,req⟩ arena
  let again : OnStreamReset.Request := ⟨{row with read := read out},{req with flags := -129,nodes := []}⟩
  if OnStreamReset.selected again != 0 || OnStreamReset.reference write (fun z _ => z) 0 again out != out then return false
  if out != m || read out 1976 != 0 || read out 2136 != -1 ||
      read out 4096 != freeTag 16 || read out 4104 != -1 || read out 4112 != -1 then return false
  for i in [:48] do
    if read out (1592+8*i) != (if i == 16 then 0 else -1) then return false
  return true

def main : IO Unit := do
  let mut count := 0
  let gens := [0, 1, 2^31, 2^32 - 1]
  for index in [0:4] do
    let offset := 2008 + min index 2 * 368
    for generation in gens do
      for wanted in gens do
        for live in [0, 1, 2^32 - 1] do
          for kind in [0, 1, 2, 3, 4, 2^32 + 3, 2^64 - 1] do
            for flags in [0, 127, 128, 129, 255, 256, 2^63, 2^64 - 1] do
              let expect := if index < 3 ∧ generation = wanted ∧ live ≠ 0 ∧ kind = 3 ∧
                  flags.testBit 7 then offset else 0
              check ⟨2008, 3⟩ offset (live * 2^32 + generation) kind flags (wanted * 2^32 + index) expect
              count := count + 1
  check ⟨2008, 3⟩ (2008 + 2*368) (2^64-1) (2^64-1) (2^64-1) (2^64-1) 0
  let last := 4048 + (1048576 - 1) * 368
  let handle := (2^32 - 1) * 2^32 + 1048576 - 1
  check ⟨4048, 1048576⟩ last (2^64-1) 3 128 handle last
  for h in [handle + 1, handle - 1, 2^64 - 1] do
    check ⟨4048, 1048576⟩ last (2^64-1) 3 32 h 0
  count := count+5
  for k in [6:17] do
    for d in [0,21845,43690,65535] do
      unless fullChain k d do
        throw (IO.userError s!"stream chain mismatch {k} {d}")
      count := count+2
  unless count = 10845 do throw (IO.userError "incomplete OnStreamReset vector set")
  IO.println s!"REFERENCE PASS {count} stream reset event vectors"
