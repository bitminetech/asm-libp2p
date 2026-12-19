import Proofs.GossipPeerDownARM64Bounds
namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000


variable {cell topic count : Word} {row : Row} {plan : Plan}

open PromiseDropPeer (record capacity)

open PromiseDropPeer.ARM64 (ObservedRun ObservedStep) in
theorem dropUnique {base : Word} {xs : DropTrace} (l : ObservedRun base s xs t)
    (r : ObservedRun base s xs u) : t = u := by
  induction l generalizing u with
  | done => cases r; rfl
  | next one _ ih =>
    cases r with
    | next two rest =>
      have eq : ∀ {a b c : State} {x y}, ObservedStep base a x b → ObservedStep base a y c → b = c := by
        intro a b c x y p q
        cases p with
        | retire i _ fetch _ =>
          cases q with
          | retire j _ fetched _ =>
            rw [Option.some.inj (fetch.symm.trans fetched)]
      cases eq one two
      exact ih rest

theorem publicDrop {v : State} (e : Boundary c s) (g : Boundary c v)
    (h : Entered c s t) (k : Entered c v u) :
    PromiseDropPeer.ARM64.events (c.base-4176) t c.a.q.promiseOffset =
      PromiseDropPeer.ARM64.events (c.base-4176) u c.a.q.promiseOffset := by
  obtain ⟨p1,t1⟩ := entryFacts e h
  obtain ⟨p2,t2⟩ := entryFacts g k
  have state := h.state.trans k.state.symm
  have argEq := h.request.trans k.request.symm
  unfold PromiseDropPeer.ARM64.events
  rw [p1,t1,p2,t2]
  have appendEq {a b x y : DropTrace} (u : a = b) (v : x = y) : a ++ x = b ++ y := by rw [u,v]
  refine appendEq ?_ (PromiseDropPeer.ARM64.scan_agrees _ _ _ _ _ _ _ ?_)
  · change PromiseDropPeer.ARM64.entryTrace _ (ptr t) (arg t) =
      PromiseDropPeer.ARM64.entryTrace _ (ptr u) (arg u)
    rw [state,argEq]
  · intro j hj
    have hit : c.a.dataWord (record c.a.table j) := .inr (.inr (.inl ⟨j,hj,rfl⟩))
    have eq := Option.some.inj ((e.inputs.promises j hj).symm.trans (g.inputs.promises j hj))
    change peek t.mem (record c.a.table j) = c.a.q.peer ↔ peek u.mem (record c.a.table j) = c.a.q.peer
    rw [h.memory,k.memory,keepData e (local6 e) _ hit,keepData g (local6 g) _ hit,eq]

theorem complete (e : Boundary c s) (ok : Uniform c plan)
    (startRun : Segment c.base s (lead c) t)
    (h : Entered c s t) :
    ∃ u, Execution c s (PromiseDropPeer.ARM64.events (c.base-4176) t c.a.q.promiseOffset) plan u ∧
      Value c s u ∧ ScoreMeshLeave.ARM64.ABI s u ∧ Same c s u.mem ∧
      NestedAll c plan c.a.cell c.a.topic c.a.q.rows ∧
      Bounded c (PromiseDropPeer.ARM64.events (c.base-4176) t c.a.q.promiseOffset) plan ∧
      ∀ ys other v, Execution c s ys other v → v = u := by
  obtain ⟨a,forget,h1,fp,slots,post,pending,bound⟩ := resume e h
  obtain ⟨u,scan,abi,z,stable,seen,flags,all,uniq⟩ :=
    loop e ok c.a.q.rows (.here _ _ _) h1 slots pending
  refine ⟨u,⟨t,a,startRun,forget,rfl,scan⟩,⟨z,?_,?_⟩,abi,same stable,all,?_,?_⟩
  · exact seen.trans (visit_agrees .arm64 (.here _ _ _) post)
  · rw [flags,fp]
  · apply totalBound _ all
    exact bound
  · rintro ys other v ⟨x,y,pre,dropRun,_,tail⟩
    have sx := segment_unique pre startRun rfl
    subst x
    have sy : y = a := dropUnique dropRun forget
    subst y
    exact uniq other v tail

end Libp2p.GossipPeerDown.ARM64
