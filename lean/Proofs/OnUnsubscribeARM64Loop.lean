import Requirements.OnUnsubscribeARM64Execution
import Proofs.OnUnsubscribeARM64PruneCall
import Proofs.OnUnsubscribeARM64RemoveCall
import Proofs.OnUnsubscribeARM64VisitEnd
import Proofs.OnUnsubscribeARM64VisitTake
import Proofs.OnUnsubscribeARM64VisitSkip
import Proofs.OnUnsubscribeARM64VisitAdvance
import Proofs.OnUnsubscribeARM64Recover

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem onePeer (e : Boundary c s) (env : Environment c s)
    (yes : active c.a.q i) (h : Visiting c s t i j) (fit : j < c.a.q.peers) :
    ∃ x u tr, Segment c.base t (moreEvents c ++ memberEvents c i j) x ∧
      Departure c i j x u tr ∧ Skipping c s u i j := by
  by_cases member : joined (c.a.q.row j)
  · obtain ⟨x,head,a⟩ := visitTake e h env yes fit member
    obtain ⟨y,first,b⟩ := invokePrune e a
    obtain ⟨z,xs,send,d⟩ := pruneCall e env b yes fit member
    obtain ⟨v,next,f⟩ := invokeRemove e d
    obtain ⟨w,ys,leave,g⟩ := removeCall e env f yes fit member
    obtain ⟨u,last,out⟩ := recover e g
    refine ⟨x,u,some (xs,ys),head,?_,out⟩
    rw [Departure,if_pos member]
    exact ⟨y,z,v,w,xs,ys,first,send,next,leave,last,rfl⟩
  · obtain ⟨x,head,a⟩ := visitSkip e h env yes fit member
    exact ⟨x,x,none,head,by rw [Departure,if_neg member];exact ⟨rfl,rfl⟩,a⟩

theorem traverse (e : Boundary c s) (env : Environment c s)
    (yes : active c.a.q i) (n : Nat) (cnt : j+n = c.a.q.peers) (h : Visiting c s t i j) :
    ∃ u tr, PeersRun c i n j t u tr ∧ Finished c s u i := by
  induction n generalizing t j with
  | zero =>
    rw [Nat.add_zero] at cnt
    subst j
    obtain ⟨u,run,out⟩ := visitEnd e h
    exact ⟨u,[],by rw [PeersRun];exact ⟨run,rfl⟩,out⟩
  | succ n ih =>
    have fit : j < c.a.q.peers := by omega
    obtain ⟨x,y,head,a,b,state⟩ := onePeer e env yes h fit
    obtain ⟨z,step,next⟩ := visitAdvance e state fit
    obtain ⟨u,tail,loop,out⟩ := ih (j:=j+1) (by omega) next
    refine ⟨u,head::tail,?_,out⟩
    rw [PeersRun]
    exact ⟨x,y,z,head,tail,a,b,step,loop,rfl⟩

end Libp2p.OnUnsubscribe.ARM64
