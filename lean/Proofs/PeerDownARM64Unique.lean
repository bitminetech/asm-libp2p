import Proofs.PeerDownARM64Notify
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem actionDetermined {base : Word} {xs ys : List ShellEvent.ARM64.Observation}
    (one : ShellEvent.ARM64.ObservedRun base s xs t)
    (two : ShellEvent.ARM64.ObservedRun base s ys u)
    (eq : xs.length = ys.length) : t = u := by
  induction one generalizing u ys with
  | done => cases two <;> simp_all
  | next a _ ih =>
    cases two with
    | done => simp at eq
    | next b tail =>
      cases a with
      | retire _ _ f _ =>
        cases b with
        | retire _ _ g _ =>
          rw [← Option.some.inj (f.symm.trans g)] at tail
          exact ih tail (Nat.succ.inj eq)

theorem releaseDetermined {base : Word} {xs ys : List PeerRelease.ARM64.Observation}
    (one : PeerRelease.ARM64.ObservedRun base s xs t)
    (two : PeerRelease.ARM64.ObservedRun base s ys u)
    (eq : xs.length = ys.length) : t = u := by
  induction one generalizing u ys with
  | done => cases two <;> simp_all
  | next a _ ih =>
    cases two with
    | done => simp at eq
    | next b tail =>
      cases a with
      | retire _ _ f _ =>
        cases b with
        | retire _ _ g _ =>
          rw [← Option.some.inj (f.symm.trans g)] at tail
          exact ih tail (Nat.succ.inj eq)

theorem copyDetermined {base : Word} {xs ys : List Copy.ARM64.Event}
    (one : Copy.ARM64.Observed base xs s t)
    (two : Copy.ARM64.Observed base ys s u)
    (eq : xs.length = ys.length) : t = u := by
  induction one generalizing u ys with
  | done => cases two <;> simp_all
  | step a _ ih =>
    cases two with
    | done => simp at eq
    | step b tail =>
      cases a with
      | exec _ _ f =>
        cases b with
        | exec _ _ g =>
          rw [← Option.some.inj (f.symm.trans g)] at tail
          exact ih tail (Nat.succ.inj eq)

theorem actionUnique (_entry : ShellEvent.ARM64.CallBoundary (c.base-88544) s c.a.q.action)
    (one : ActionReserve.ARM64.Run (c.base-88544) s t c.a.q.action) (two : ActionReserve.ARM64.Run (c.base-88544) s u c.a.q.action) :
    t = u := by
  exact actionDetermined one two rfl

theorem releaseUnique (_entry : PeerRelease.ARM64.CallBoundary (c.base-57824) s c.a.q.release)
    (one : PeerRelease.ARM64.Run (c.base-57824) s t c.a.q.release) (two : PeerRelease.ARM64.Run (c.base-57824) s u c.a.q.release) :
    t = u := by
  exact releaseDetermined one two rfl

theorem copyUnique (one : Copy.ARM64.Serial (c.base-90320) s t)
    (two : Copy.ARM64.Serial (c.base-90320) s u) : t = u := by
  exact copyDetermined one two rfl

theorem publishUnique {m r a v w m' r' a' v' w' : State}
    (entry : PublishEntry c m w)
    (one : PublishRun c s m r a v w t)
    (two : PublishRun c s m' r' a' v' w' u) : t = u := by
  obtain ⟨p1,q1,g1⟩ := one
  obtain ⟨p2,q2,g2⟩ := two
  cases segment_unique p1 p2 rfl
  cases actionUnique (c:=c) entry.1 q1 q2
  by_cases fit : ShellEvent.Fits c.a.q.action
  · rw [if_pos fit] at g1 g2
    obtain ⟨r1,s1,t1,h1⟩ := g1
    obtain ⟨r2,s2,t2,h2⟩ := g2
    cases segment_unique r1 r2 rfl
    cases segment_unique s1 s2 rfl
    cases segment_unique t1 t2 rfl
    exact copyUnique (c:=c) h1 h2
  · rw [if_neg fit] at g1 g2
    exact segment_unique g1.1 g2.1 rfl

theorem closeUnique {a b m z a' b' m' z' : State}
    (entry : CloseEntry c m)
    (one : CloseRun c s a b m z t)
    (two : CloseRun c s a' b' m' z' u) : t = u := by
  obtain ⟨p1,q1,g1,r1⟩ := one
  obtain ⟨p2,q2,g2,r2⟩ := two
  cases segment_unique p1 p2 rfl
  cases segment_unique q1 q2 rfl
  have same : z = z' := by
    by_cases keep : retained c.a.q
    · rw [if_pos keep] at g1 g2
      exact segment_unique g1.2 g2.2 rfl
    · rw [if_neg keep] at g1 g2
      cases segment_unique g1.1 g2.1 rfl
      exact releaseUnique (c:=c) (entry keep).1 g1.2 g2.2
  cases same
  exact segment_unique r1 r2 rfl


end Libp2p.PeerDown.ARM64
