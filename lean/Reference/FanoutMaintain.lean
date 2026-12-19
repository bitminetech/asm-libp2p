import Reference.Candidates
import Reference.Shuffle
import Reference.TopicTidy

namespace Libp2p.FanoutMaintain

abbrev Word := BitVec 64
abbrev Index := BitVec 32
abbrev word := BitVec.ofNat 64

structure Request where
  count : Nat
  stride : Nat
  degree : Nat
  floor : Word
  now : Word
  last : Word
  ttl : Word
  used : Word
  flags : Word
  peers : Word
  mesh : Word
  key : Shuffle.Key
  counter : Word
  rows : Nat → Candidates.Row

def expired (q : Request) := q.ttl < q.now - q.last

instance (q : Request) : Decidable (expired q) := by
  unfold expired
  infer_instance

def intake (q : Request) : Candidates.Request :=
  ⟨q.count,q.stride,4,0,q.floor,q.now,q.rows⟩

def retained (q : Request) :=
  if expired q then [] else Candidates.reference (intake q)

def goal (q : Request) := if expired q then 0 else q.degree
def deficit (q : Request) := goal q - (retained q).length

def usedAfter (q : Request) :=
  if expired q then TopicTidy.reference q.used q.flags q.peers q.mesh 0 else q.used

def cleared (q : Request) (i : Nat) :=
  let row := q.rows i
  if i < q.count then { row with membership := row.membership &&& ~~~4 } else row

def mark (rows : Nat → Candidates.Row) (index : Index) (i : Nat) :=
  let row := rows i
  if i = index.toNat then { row with membership := row.membership ||| 4 } else row

def survivors (q : Request) := (retained q).foldl mark (cleared q)

def initial (q : Request) : Candidates.Request :=
  ⟨q.count,q.stride,0,4,q.floor,q.now,survivors q⟩

def pool (q : Request) := Candidates.reference (initial q)

def permuted (q : Request) :=
  Shuffle.reference q.key q.counter (pool q).length (fun i => (pool q)[i]?.getD 0)

def limit (q : Request) := min (pool q).length (deficit q)

def selected (q : Request) := (List.range (limit q)).map (permuted q)

def finalRows (q : Request) := (selected q).foldl mark (survivors q)

def counterAfter (q : Request) :=
  if (retained q).length < goal q then Shuffle.next q.counter (pool q).length else q.counter

def sizeAfter (q : Request) := word (retained q).length + word (limit q)

/-- Reclaim an expired topic when nothing retains it. Otherwise keep the
    eligible fanout members and fill the deficit without replacement. -/
def reference (q : Request) :=
  (0#64, usedAfter q, sizeAfter q, counterAfter q, finalRows q)

end Libp2p.FanoutMaintain
