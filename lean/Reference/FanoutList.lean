import Reference.Candidates
import Reference.Shuffle

namespace Libp2p.FanoutList

abbrev Word := BitVec 64
abbrev Index := BitVec 32
abbrev word := BitVec.ofNat 64

structure Request where
  count : Nat
  stride : Nat
  degree : Nat
  floor : Word
  now : Word
  previous : Word
  key : Shuffle.Key
  counter : Word
  rows : Nat → Candidates.Row

def initial (q : Request) : Candidates.Request :=
  ⟨q.count,q.stride,0,0,q.floor,q.now,q.rows⟩

def pool (q : Request) := Candidates.reference (initial q)

def permuted (q : Request) :=
  Shuffle.reference q.key q.counter (pool q).length (fun i => (pool q)[i]?.getD 0)

def limit (q : Request) := min (pool q).length q.degree

def selected (q : Request) :=
  if q.previous = 0 then (List.range (limit q)).map (permuted q) else []

def mark (rows : Nat → Candidates.Row) (index : Index) (i : Nat) :=
  let row := rows i
  if i = index.toNat then { row with membership := row.membership ||| 4 } else row

def finalRows (q : Request) := (selected q).foldl mark q.rows

def finalScan (q : Request) : Candidates.Request :=
  ⟨q.count,q.stride,4,0,0xfff0000000000000,q.now,finalRows q⟩

def counterAfter (q : Request) :=
  if q.previous = 0 then Shuffle.next q.counter (pool q).length else q.counter

def sizeAfter (q : Request) :=
  if q.previous = 0 then word (limit q) else q.previous

/-- Fill an empty fanout once. The list used for publication always follows peer
    table order, independent of the order in which the chosen peers were marked. -/
def reference (q : Request) :=
  (0#64, q.now, sizeAfter q, counterAfter q, finalRows q, Candidates.reference (finalScan q))

end Libp2p.FanoutList
