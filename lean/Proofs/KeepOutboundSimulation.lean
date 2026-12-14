import Proofs.KeepOutboundLoops

namespace Libp2p.KeepOutbound

open Reference.KeepOutbound
set_option maxHeartbeats 1200000

/-- A count step or search step includes at most one direction lookup.
    The transition from the initial count to search needs no lookup. -/
inductive Edge (x : Input) : Cursor → Cursor → Prop
  | counted {i total} (inside : i < prefixSize x) (le : total ≤ i)
      (bit : Bool) (known : Classified x.outbound x.peers i bit) :
      Edge x ⟨.count,x.peers,i,0,total⟩ ⟨.count,x.peers,i+1,0,total+bit.toNat⟩
  | start {total} (le : total ≤ prefixSize x) :
      Edge x ⟨.count,x.peers,prefixSize x,0,total⟩ ⟨.forward,x.peers,prefixSize x,prefixSize x,total⟩
  | skip {ps i j total} (valid : Valid x ⟨.forward,ps,i,j,total⟩)
      (need : total < x.quota) (inside : i < x.peers.length) (bit : Classified x.outbound ps i false) :
      Edge x ⟨.forward,ps,i,j,total⟩ ⟨.forward,ps,i+1,j,total⟩
  | candidate {ps i j total} (valid : Valid x ⟨.forward,ps,i,j,total⟩)
      (need : total < x.quota) (inside : i < x.peers.length) (bit : Classified x.outbound ps i true) :
      Edge x ⟨.forward,ps,i,j,total⟩ ⟨.reverse,ps,i,j,total⟩
  | retain {ps i j total} (valid : Valid x ⟨.reverse,ps,i,j+1,total⟩)
      (bit : Classified x.outbound ps j true) :
      Edge x ⟨.reverse,ps,i,j+1,total⟩ ⟨.reverse,ps,i,j,total⟩
  | swap {ps i j total} (valid : Valid x ⟨.reverse,ps,i,j+1,total⟩)
      (bit : Classified x.outbound ps j false) (room : total < prefixSize x) :
      Edge x ⟨.reverse,ps,i,j+1,total⟩ ⟨.forward,exchange ps (j,i),i+1,j,total+1⟩

inductive Stop (x : Input) : Cursor → Prop
  | enough {ps i j total} (valid : Valid x ⟨.forward,ps,i,j,total⟩) (met : x.quota ≤ total) :
      Stop x ⟨.forward,ps,i,j,total⟩
  | exhausted {ps j total} (valid : Valid x ⟨.forward,ps,x.peers.length,j,total⟩) (need : total < x.quota) :
      Stop x ⟨.forward,ps,x.peers.length,j,total⟩
  | full {ps i total} (valid : Valid x ⟨.reverse,ps,i,0,total⟩) :
      Stop x ⟨.reverse,ps,i,0,total⟩

def allowance (q : Cursor) (n : Nat) : Nat :=
  64 * n + (match q.phase with | .count => 32 | _ => 16)

structure Simulation (x : Input) (S : Type) (E : Type) where
  run : S → List E → S → Prop
  join : ∀ {s t u a b}, run s a t → run t b u → run s (a ++ b) u
  inv : Cursor → S → Prop
  done : List Peer → S → Prop
  step : ∀ {q q' s}, Edge x q q' → inv q s →
    ∃ t tr, run s tr t ∧ tr.length ≤ (if q.phase == .count && q'.phase == .forward then 16 else 64)
      ∧ inv q' t
  stop : ∀ {q s}, Stop x q → inv q s →
    ∃ t tr, run s tr t ∧ tr.length ≤ 16 ∧ done q.peers t

variable {x : Input} {S E : Type} (m : Simulation x S E)

def Reaches (q : Cursor) (ps : List Peer) (n : Nat) :=
  ∀ s, m.inv q s → ∃ t tr, m.run s tr t ∧ tr.length ≤ allowance q n ∧ m.done ps t

theorem advance {q q' : Cursor} {ps : List Peer} {n : Nat}
    (edge : Edge x q q') (rest : Reaches m q' ps n) : Reaches m q ps (n+1) := by
  intro s h
  obtain ⟨t,a,run,le,inv⟩ := m.step edge h
  obtain ⟨u,b,tail,size,done⟩ := rest t inv
  refine ⟨u,a++b,m.join run tail,?_,done⟩
  rw [List.length_append]
  cases edge <;> simp [allowance] at size le ⊢ <;> omega

theorem stopped {q : Cursor} (last : Stop x q) : Reaches m q q.peers 0 := by
  intro s h
  obtain ⟨t,a,run,le,done⟩ := m.stop last h
  exact ⟨t,a,run,by cases last <;> exact le,done⟩

theorem simulate {q : Cursor} {ps : List Peer} {n : Nat} (walk : Walk x q ps n) :
    Reaches m q ps n := by
  induction walk with
  | counted inside le b known _ ih => exact advance m (.counted inside le b known) ih
  | start le _ ih =>
    intro s h
    obtain ⟨t,a,run,lim,inv⟩ := m.step (.start le) h
    obtain ⟨u,b,tail,size,done⟩ := ih t inv
    refine ⟨u,a++b,m.join run tail,?_,done⟩
    simp [allowance] at size lim ⊢
    omega
  | enough ok met => exact stopped m (.enough ok met)
  | exhausted ok need => exact stopped m (.exhausted ok need)
  | skip ok need inside bit _ ih => exact advance m (.skip ok need inside bit) ih
  | candidate ok need inside bit _ ih => exact advance m (.candidate ok need inside bit) ih
  | full ok => exact stopped m (.full ok)
  | retain ok bit _ ih => exact advance m (.retain ok bit) ih
  | swap ok bit room _ ih => exact advance m (.swap ok bit room) ih

theorem loopBound {s : S} (init : m.inv ⟨.count,x.peers,0,0,0⟩ s) :
    ∃ t tr, m.run s tr t ∧ tr.length ≤ 64 * (x.peers.length + prefixSize x) + 32 ∧
      m.done (adjust x) t := by
  obtain ⟨n,le,walk⟩ := completeWalk x
  obtain ⟨u,a,run,size,done⟩ := simulate m walk s init
  exact ⟨u,a,run,by change a.length ≤ 64*n+32 at size;omega,done⟩

end Libp2p.KeepOutbound
