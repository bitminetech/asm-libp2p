import Proofs.PeerDownX86_64Notify
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem copyDetermined {base stop : Word} {path : List Copy.X86_64.Site} {xs ys : List Observation}
    (one : Copy.X86_64.Observed base stop path xs s t)
    (two : Copy.X86_64.Observed base stop path ys s u) : t = u := by
  induction one generalizing u ys with
  | done => cases two;rfl
  | next _ _ _ _ _ ih =>
    cases two with
    | next _ _ _ _ tail => exact ih tail

theorem actionUnique (entry : ShellEvent.X86_64.Boundary (actionRights rights) (c.base-92816) s c.a.q.action)
    (one : ActionReserve.X86_64.Run (actionRights rights) (c.base-92816) s t c.a.q.action) (two : ActionReserve.X86_64.Run (actionRights rights) (c.base-92816) s u c.a.q.action) :
    t = u := by
  obtain ⟨_,_,_,uniq,_⟩ := ActionReserve.X86_64.equal.termination _ _ _ _ entry
  exact (uniq _ _ one).1.trans (uniq _ _ two).1.symm

theorem releaseUnique (entry : PeerRelease.X86_64.Boundary rights (c.base-61152) s c.a.q.release)
    (one : PeerRelease.X86_64.Run rights (c.base-61152) s t c.a.q.release) (two : PeerRelease.X86_64.Run rights (c.base-61152) s u c.a.q.release) :
    t = u := by
  obtain ⟨_,_,_,uniq,_⟩ := PeerRelease.X86_64.equal.termination _ _ _ _ entry
  exact (uniq _ _ one).1.trans (uniq _ _ two).1.symm

theorem copyUnique (one : Copy.X86_64.Serial (c.base-94480) s t)
    (two : Copy.X86_64.Serial (c.base-94480) s u) : t = u := by
  exact copyDetermined one two

theorem publishUnique {m r a v w m' r' a' v' w' : Cpu}
    (entry : PublishEntry rights c m w)
    (one : PublishRun rights c s m r a v w t)
    (two : PublishRun rights c s m' r' a' v' w' u) : t = u := by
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

theorem closeUnique {a b m z a' b' m' z' : Cpu}
    (entry : CloseEntry rights c m)
    (one : CloseRun rights c s a b m z t)
    (two : CloseRun rights c s a' b' m' z' u) : t = u := by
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


end Libp2p.PeerDown.X86_64
