import Reference.Candidates
import Requirements.SortScore

namespace Libp2p.Candidates

abbrev key := SortScore.key
def cell (list : Word) (j : Nat) := list + word (4*j)
def peer (p : Word) (i : Nat) := p + word (184*i)
def entry (p : Word) (q : Request) (i : Nat) := p + word (q.stride*i)

structure Valid (q : Request) : Prop where
  capacity : q.count ≤ 65536
  strideMin : 64 ≤ q.stride
  strideMax : q.stride ≤ 64 * 65536
  strideAligned : q.stride % 64 = 0

def Contents (load : Word → Index) (list : Word) (xs : List Index) : Prop :=
  ∀ i x, xs[i]? = some x → load (cell list i) = x

def Transfer (load : Word → Word) (p : Word) (q : Request) : Prop :=
  load p = word q.count ∧ load (p+8) = word q.stride ∧ load (p+16) = q.need ∧
  load (p+24) = q.refuse ∧ load (p+32) = q.floor ∧ load (p+40) = q.now

def Inputs (load : Word → Word) (read : Word → Index) (p t : Word) (q : Request) : Prop :=
  ∀ i, i < q.count →
    read (peer p i + 4) = (q.rows i).state ∧
    load (peer p i + 72) = (q.rows i).flags ∧
    load (peer p i + 80) = (q.rows i).stream ∧
    load (peer p i + 160) = (q.rows i).score ∧
    load (entry t q i) = (q.rows i).membership ∧
    load (entry t q i + 16) = (q.rows i).backoff

inductive Source (p t d : Word) (q : Request) : Word → Nat → Prop
  | count : Source p t d q d 8
  | stride : Source p t d q (d+8) 8
  | need : Source p t d q (d+16) 8
  | refuse : Source p t d q (d+24) 8
  | floor : Source p t d q (d+32) 8
  | now : Source p t d q (d+40) 8
  | state {i : Nat} (h : i < q.count) : Source p t d q (peer p i + 4) 4
  | flags {i : Nat} (h : i < q.count) : Source p t d q (peer p i + 72) 8
  | stream {i : Nat} (h : i < q.count) : Source p t d q (peer p i + 80) 8
  | score {i : Nat} (h : i < q.count) : Source p t d q (peer p i + 160) 8
  | membership {i : Nat} (h : i < q.count) : Source p t d q (entry t q i) 8
  | backoff {i : Nat} (h : i < q.count) : Source p t d q (entry t q i + 16) 8

def columnBytes (q : Request) := if q.count = 0 then 0 else (q.count-1)*q.stride+64

end Libp2p.Candidates
