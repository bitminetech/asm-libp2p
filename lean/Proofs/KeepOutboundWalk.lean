import Proofs.KeepOutboundCursor

namespace Libp2p.KeepOutbound

open Reference.KeepOutbound
set_option maxHeartbeats 1200000

/-- The three loop heads distinguish the initial count, forward search and
    reverse search. The reverse search runs only after classifying a candidate. -/
inductive Phase where
  | count | forward | reverse
  deriving DecidableEq

structure Cursor where
  phase : Phase
  peers : List Peer
  i : Nat
  j : Nat
  total : Nat

def Classified (f : Peer → Bool) (ps : List Peer) (k : Nat) (b : Bool) : Prop :=
  ∃ v, ps[k]? = some v ∧ f v = b

def Valid (x : Input) (q : Cursor) : Prop :=
  q.peers.Perm x.peers ∧ q.total ≤ prefixSize x ∧
    match q.phase with
    | .count => q.total ≤ q.i ∧ q.i ≤ prefixSize x
    | .forward => prefixSize x ≤ q.i ∧ q.i ≤ x.peers.length ∧ q.j ≤ prefixSize x
    | .reverse => prefixSize x ≤ q.i ∧ q.i < x.peers.length ∧ q.j ≤ prefixSize x ∧ q.total < x.quota

/-- The final argument counts calls of the direction lookup. -/
inductive Walk (x : Input) : Cursor → List Peer → Nat → Prop
  | counted {i total n result} (inside : i < prefixSize x) (le : total ≤ i)
      (bit : Bool) (known : Classified x.outbound x.peers i bit)
      (rest : Walk x ⟨.count,x.peers,i+1,0,total+bit.toNat⟩ result n) :
      Walk x ⟨.count,x.peers,i,0,total⟩ result (n+1)
  | start {total n result} (le : total ≤ prefixSize x)
      (rest : Walk x ⟨.forward,x.peers,prefixSize x,prefixSize x,total⟩ result n) :
      Walk x ⟨.count,x.peers,prefixSize x,0,total⟩ result n
  | enough {ps i j total} (valid : Valid x ⟨.forward,ps,i,j,total⟩) (met : x.quota ≤ total) :
      Walk x ⟨.forward,ps,i,j,total⟩ ps 0
  | exhausted {ps j total} (valid : Valid x ⟨.forward,ps,x.peers.length,j,total⟩) (need : total < x.quota) :
      Walk x ⟨.forward,ps,x.peers.length,j,total⟩ ps 0
  | skip {ps i j total result n} (valid : Valid x ⟨.forward,ps,i,j,total⟩)
      (need : total < x.quota) (inside : i < x.peers.length) (bit : Classified x.outbound ps i false)
      (rest : Walk x ⟨.forward,ps,i+1,j,total⟩ result n) :
      Walk x ⟨.forward,ps,i,j,total⟩ result (n+1)
  | candidate {ps i j total result n} (valid : Valid x ⟨.forward,ps,i,j,total⟩)
      (need : total < x.quota) (inside : i < x.peers.length) (bit : Classified x.outbound ps i true)
      (rest : Walk x ⟨.reverse,ps,i,j,total⟩ result n) :
      Walk x ⟨.forward,ps,i,j,total⟩ result (n+1)
  | full {ps i total} (valid : Valid x ⟨.reverse,ps,i,0,total⟩) :
      Walk x ⟨.reverse,ps,i,0,total⟩ ps 0
  | retain {ps i j total result n} (valid : Valid x ⟨.reverse,ps,i,j+1,total⟩)
      (bit : Classified x.outbound ps j true)
      (rest : Walk x ⟨.reverse,ps,i,j,total⟩ result n) :
      Walk x ⟨.reverse,ps,i,j+1,total⟩ result (n+1)
  | swap {ps i j total result n} (valid : Valid x ⟨.reverse,ps,i,j+1,total⟩)
      (bit : Classified x.outbound ps j false) (room : total < prefixSize x)
      (rest : Walk x ⟨.forward,exchange ps (j,i),i+1,j,total+1⟩ result n) :
      Walk x ⟨.reverse,ps,i,j+1,total⟩ result (n+1)

theorem unvisited_tail {f : Peer → Bool} {ps : List Peer} {x : MarkedPosition}
    {xs : List MarkedPosition} (h : Unvisited f ps (x::xs)) : Unvisited f ps xs :=
  fun p hp => h p (by simp [hp])

theorem unvisited_first {f : Peer → Bool} {ps : List Peer} {i : Nat} {b : Bool}
    {xs : List MarkedPosition} (h : Unvisited f ps ((i,b)::xs)) : Classified f ps i b :=
  h _ List.mem_cons_self

def searchResult (missing i : Nat) (xs ys : List MarkedPosition) (ps : List Peer) :=
  match nextInbound xs with
  | none => ps
  | some (j,rest) => (scanPlan (missing-1) rest ys).foldl exchange (exchange ps (j,i))

end Libp2p.KeepOutbound
