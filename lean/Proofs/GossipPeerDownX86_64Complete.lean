import Proofs.GossipPeerDownX86_64Bounds
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000


variable {cell topic count : Word} {row : Row} {plan : Plan}

open PromiseDropPeer (record capacity)

theorem publicDrop {v : Cpu} (e : Boundary rights c s) (g : Boundary rights c v)
    (h : Entered c s t) (k : Entered c v u) :
    PromiseDropPeer.X86_64.events (c.base-4112) t c.a.q.promiseOffset =
      PromiseDropPeer.X86_64.events (c.base-4112) u c.a.q.promiseOffset := by
  obtain ⟨p1,t1⟩ := entryFacts e h
  obtain ⟨p2,t2⟩ := entryFacts g k
  have state := h.state.trans k.state.symm
  have argEq := h.request.trans k.request.symm
  unfold PromiseDropPeer.X86_64.events
  rw [p1,t1,p2,t2,h.stack,k.stack]
  have appendEq {a b x y : DropTrace} (u : a = b) (v : x = y) : a ++ x = b ++ y := by rw [u,v]
  refine appendEq ?_ (PromiseDropPeer.X86_64.scan_agrees _ _ _ _ _ _ _ _ ?_)
  · change PromiseDropPeer.X86_64.setupTrace _ (ptr t) (arg t) =
      PromiseDropPeer.X86_64.setupTrace _ (ptr u) (arg u)
    rw [state,argEq]
  · intro j hj
    have hit : c.a.dataWord (record c.a.table j) := .inr (.inr (.inl ⟨j,hj,rfl⟩))
    have eq := Option.some.inj ((e.inputs.promises j hj).symm.trans (g.inputs.promises j hj))
    change peek t.mem (record c.a.table j) = c.a.q.peer ↔ peek u.mem (record c.a.table j) = c.a.q.peer
    rw [h.memory,k.memory,keepData e (local5 e) _ hit,keepData g (local5 g) _ hit,eq]

theorem complete (e : Boundary rights c s) (ok : Uniform c plan)
    (startRun : Segment rights c.base s (lead c) t)
    (h : Entered c s t) :
    ∃ u, Execution rights c s (PromiseDropPeer.X86_64.events (c.base-4112) t c.a.q.promiseOffset) plan u ∧
      Value c s u ∧ ScoreMeshLeave.X86_64.ABI s u ∧ Same c s u.mem ∧
      NestedAll c plan c.a.cell c.a.topic c.a.q.rows ∧
      Bounded c (PromiseDropPeer.X86_64.events (c.base-4112) t c.a.q.promiseOffset) plan ∧
      ∀ ys other v, Execution rights c s ys other v → v = u := by
  obtain ⟨a,forget,h1,fp,slots,post,pending,bound⟩ := resume e h
  obtain ⟨u,scan,abi,z,stable,seen,flags,all,uniq⟩ :=
    loop e ok c.a.q.rows (.here _ _ _) h1 slots pending
  refine ⟨u,⟨t,a,startRun,forget,rfl,scan⟩,⟨z,?_,?_⟩,abi,same stable,all,?_,?_⟩
  · exact seen.trans (visit_agrees .x86_64 (.here _ _ _) post)
  · rw [flags,fp]
  · apply totalBound _ all
    exact bound
  · rintro ys other v ⟨x,y,pre,dropRun,_,tail⟩
    have sx := segment_unique pre startRun rfl
    subst x
    have sy : y = a := (PromiseDropPeer.X86_64.deterministic forget dropRun).1
    subst y
    exact uniq other v tail

end Libp2p.GossipPeerDown.X86_64
