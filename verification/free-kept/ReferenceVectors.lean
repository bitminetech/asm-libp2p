import Reference.FreeKept

open Libp2p.HeapFree

private def logWrite (m : List Edit) (a x : Word) := (a.toNat,x)::m
private def recordArg (m : List Edit) (x : Word) := (0,x)::m
private def sample (k last direction mode : Nat) : Bool := Id.run do
  let pos := ((direction % (2^last)) / (2^k)) * (2^k)
  let buddy := fun j => ((pos / (2^j)) ^^^ 1) * (2^j)
  let extra := last ≤ 12
  let occupied := mode &&& 8 != 0 && last < 16 && last > k
  let mut used := 65536
  let mut blocks : List (Nat × Word × Option Nat × Option Nat) := []
  let mut removed : List Edit := []
  let mut heads : List (Nat × Nat) := []
  for j in [k:last] do
    let x := buddy j
    let mut prev := if extra ∧ mode &&& 1 ≠ 0 then some (16384+2^j) else none
    let next := if extra ∧ mode &&& 2 ≠ 0 then some (32768+2^j) else none
    used := used - 2^j
    if prev.isSome then used := used - 2^j
    if next.isSome then used := used - 2^j
    if occupied && j == k then
      if prev.isNone then prev := some (2^last)
      heads := (j,2^last) :: heads
    else
      heads := (j,prev.getD x) :: heads
    blocks := (x,word (2^32+j),next,prev) :: blocks
    removed := removed ++ [(4096+x,word j)]
    let target := match prev with
      | some n => 4096+n+8
      | none => 1592+8*j
    removed := removed ++ [(target,word (next.getD (2^64-1)))]
    if let some n := next then
      removed := removed ++ [(4096+n+16,word (prev.getD (2^64-1)))]
  if occupied then
    blocks := (2^last,word (2^32+k),none,none) :: blocks
    used := used - 2^k
  let old := decide extra && mode &&& 4 != 0
  if old then
    heads := (last,49152) :: heads
    used := used - 2^last
  let find := fun x => (blocks.lookup x).getD (word k,none,none)
  let q : Request := ⟨4096,16,used,some ⟨pos,k⟩,fun x => (find x).1,
    fun x => (find x).2.1,fun x => (find x).2.2,fun j => heads.lookup j⟩
  let writes : List Edit := [(1976,word (used-2^k))] ++ removed ++
    [(4096,word (2^32+last)),(4104,if old then 49152 else -1),(4112,-1)] ++
    (if old then [(4096+49152+16,0)] else []) ++ [(1592+8*last,0)]
  return q.offset == word (4096+pos+16) &&
    (Libp2p.FreeKept.reference logWrite recordArg 0 [q] []).reverse ==
      [(1984,0),(0,q.offset)] ++ writes

private def write (m : Array Word) (a x : Word) := m.set! (a.toNat/8) x
private def read (m : Array Word) (a : Nat) := m[a/8]!
private def linkAt (m : Array Word) (a : Nat) : Option Nat :=
  let x := read m a
  if x == -1 then none else some x.toNat

private def fullChain (k d : Nat) : Bool := Id.run do
  let size := 2^k
  let n := 65536/size
  let pos := fun i => (i ^^^ (d % n))*size
  let mut arena : Array Word := Array.replicate 8704 (-1)
  arena := write arena 1464 4096
  arena := write arena 1472 65536
  arena := write arena 1976 65536
  arena := write arena 1984 (word (4096+pos 0+16))
  for i in [:n] do
    arena := write arena (word (4096+pos i)) (word k)
    arena := write arena (word (4096+pos i+8)) (if i+1 == n then 0 else word (4096+pos (i+1)+16))
  let mut nodes := []
  let mut m := arena
  for i in [:n] do
    let snapshot := m
    let q : Request := ⟨4096,16,(read snapshot 1976).toNat,some ⟨pos i,k⟩,
      fun x => read snapshot (4096+x),fun x => linkAt snapshot (4096+x+8),
      fun x => linkAt snapshot (4096+x+16),fun j => linkAt snapshot (1592+8*j)⟩
    if read m 1984 != q.offset then return false
    nodes := q :: nodes
    m := write m 1984 (read m (4096+pos i+8))
    m := expected write 0 q m
  let out := Libp2p.FreeKept.reference write (fun z _ => z) 0 nodes.reverse arena
  if out != m || read out 1976 != 0 || read out 1984 != 0 ||
      read out 4096 != freeTag 16 || read out 4104 != -1 || read out 4112 != -1 then return false
  for i in [:48] do
    if read out (1592+8*i) != (if i == 16 then 0 else -1) then return false
  return true

def main : IO Unit := do
  unless (Libp2p.FreeKept.reference logWrite recordArg 0 [] []).isEmpty do
    throw (IO.userError "unexpected empty-list write")
  let mut count := 1
  for k in [6:17] do
    for last in [k:17] do
      for d in [0,65535,21845,43690] do
        for m in [:16] do
          unless sample k last d m do
            throw (IO.userError s!"release mismatch {k} {last} {d} {m}")
          count := count+1
  for k in [6:17] do
    for d in [0,65535,21845,43690] do
      unless fullChain k d do
        throw (IO.userError s!"kept chain mismatch {k} {d}")
      count := count+1
  IO.println s!"kept list release passed {count} cases"
