import Proofs.ConnOutARM64Setup
import Proofs.NoiseOutARM64Equal

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request}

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
    (h : MsPut.ARM64.ObservedStep b s o t) (g : MsPut.ARM64.ObservedStep b s o' u) : t = u := by
  cases h with
  | retire i _ fetch _ =>
    cases g with
    | retire j _ fetch' _ => rw [Option.some.inj (fetch.symm.trans fetch')]

private theorem leaf_unique {b : Word} {s t u : State} {xs ys : List Observation}
    (h : MsPut.ARM64.ObservedRun b s xs t) (g : MsPut.ARM64.ObservedRun b s ys u)
    (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next step _ ih =>
    cases g with
    | done => simp at len
    | next step' rest' =>
      cases leaf_step step step'
      exact ih rest' (Nat.succ.inj len)

attribute [local irreducible] Program.evalInst NoiseOut.ARM64.program

private theorem observed_deterministic (base : Word) {s l r : State} {i j : NoiseOut.ARM64.Access}
    (left : NoiseOut.ARM64.ObservedStep (NoiseOut.ARM64.program base) s l i) (right : NoiseOut.ARM64.ObservedStep (NoiseOut.ARM64.program base) s r j) :
    l = r := by
  cases left with
  | @exec leftInst _ leftFetch _ _ =>
    cases right with
    | @exec rightInst _ rightFetch _ _ =>
      have same := Option.some.inj (leftFetch.symm.trans rightFetch)
      rw [same]

private theorem retirement_deterministic (base : Word) {s l r : State} {events : List NoiseOut.ARM64.Access}
    (left : NoiseOut.ARM64.Retires (NoiseOut.ARM64.program base) events s l) (right : NoiseOut.ARM64.Retires (NoiseOut.ARM64.program base) events s r) :
    l = r := by
  induction left generalizing r with
  | done => cases right; rfl
  | next step tail ih =>
    cases right with
    | next other rest =>
      have same := observed_deterministic base step other
      cases same
      exact ih rest

theorem unique {x : State} (h : Run b s t q) (g : Run b s x q) : t = x := by
  obtain ⟨a,u,c,v,h₁,_,h₂,h₃,_,h₄,h₅⟩ := h
  obtain ⟨a',u',c',v',g₁,_,g₂,g₃,_,g₄,g₅⟩ := g
  cases segment_unique h₁ g₁ rfl
  cases leaf_unique h₂ g₂ rfl
  cases segment_unique h₃ g₃ rfl
  cases retirement_deterministic _ h₄ g₄
  exact segment_unique h₅ g₅ rfl

end Libp2p.ConnOut.ARM64
