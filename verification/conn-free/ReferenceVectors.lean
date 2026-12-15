import Reference.ConnFree

open Libp2p.HeapFree

private def run (q : Request) (slot live : Nat) : List (Nat × Word × Word) :=
  Libp2p.ConnFree.reference (fun xs p v => xs ++ [(8,p,v)]) (fun xs p => xs ++ [(4,p,0)])
    (fun xs => xs ++ [(8,128,q.offset)]) 0 ⟨q,slot,live⟩ []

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
  let slot := 2048 + 8*(mode % 15)
  let expected := [(8,word (slot+128),0),(4,word (slot+4),0),(8,1584,word (if mode == 15 then 65534 else mode)),(8,128,word (4096+pos+16))] ++
    writes.map (fun x => (8,word x.1,x.2))
  return run q slot (if mode == 15 then 65535 else mode+1) == expected

def main : IO Unit := do
  let empty : Request := ⟨4096,16,0,none,fun _ => 0,fun _ => none,fun _ => none,fun _ => none⟩
  unless run empty 2048 1 == [(8,2176,0),(4,2052,0),(8,1584,0),(8,128,0)] do
    throw (IO.userError "unexpected zero-offset write")
  let mut count := 1
  for k in [6:17] do
    for last in [k:17] do
      for d in [0,65535,21845,43690] do
        for m in [:16] do
          unless sample k last d m do
            throw (IO.userError s!"release mismatch {k} {last} {d} {m}")
          count := count+1
  IO.println s!"connection release passed {count} cases"
