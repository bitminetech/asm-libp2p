import Requirements.PeerEvictARM64Equal
import Proofs.IdxFindARM64Equal

namespace Libp2p.PeerEvict.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

private theorem segment_unique {b : Word} {s t u : State} {xs ys : List Observation}
    (h : Segment b s xs t) (g : Segment b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | step i pc live fetch grant rest ih =>
    cases g with
    | stop => simp at len
    | step j _ _ fetch' _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

private theorem leaf_step {b : Word} {s t u : State} {o o' : Observation}
    (h : PeerRelease.ARM64.ObservedStep b s o t) (g : PeerRelease.ARM64.ObservedStep b s o' u) : t = u := by
  cases h with
  | retire i _ fetch _ =>
    cases g with
    | retire j _ fetch' _ => rw [Option.some.inj (fetch.symm.trans fetch')]

private theorem leaf_unique {b : Word} {s t u : State} {xs ys : List Observation}
    (h : PeerRelease.ARM64.ObservedRun b s xs t) (g : PeerRelease.ARM64.ObservedRun b s ys u)
    (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next step _ ih =>
    cases g with
    | done => simp at len
    | next step' rest' =>
      cases leaf_step step step'
      exact ih rest' (Nat.succ.inj len)

theorem unique {b : Word} {s t u : State} {q : Request}
    (h : Run b s t q) (g : Run b s u q) : t = u := by
  obtain ⟨a,v,start,mid,_,stop⟩ := h
  obtain ⟨d,w,start',mid',_,stop'⟩ := g
  have eq := segment_unique start start' rfl
  subst d
  have same : v = w := by
    rcases mid with ⟨no,rfl⟩|⟨i,yes,_,_,_,_,_,inner⟩ <;>
      rcases mid' with ⟨no',rfl⟩|⟨j,yes',_,_,_,_,_,inner'⟩
    · rfl
    · simp [no] at yes'
    · simp [no'] at yes
    · exact leaf_unique inner inner' rfl
  subst w
  exact segment_unique stop stop' rfl

end Libp2p.PeerEvict.ARM64
