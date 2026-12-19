import Requirements.OnUnsubscribeX86_64Execution
import Proofs.OnUnsubscribeX86_64PruneCall
import Proofs.OnUnsubscribeX86_64RemoveCall
import Proofs.OnUnsubscribeX86_64VisitEnd
import Proofs.OnUnsubscribeX86_64VisitTake
import Proofs.OnUnsubscribeX86_64VisitSkip
import Proofs.OnUnsubscribeX86_64VisitAdvance
import Proofs.OnUnsubscribeX86_64Recover

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem onePeer (e : Boundary rights c s) (env : Environment rights c s)
    (yes : active c.a.q i) (h : Visiting c s t i j) (fit : j < c.a.q.peers) :
    ∃ x u tr, Segment rights c.base t (moreEvents c ++ memberEvents c i j) x ∧
      Departure rights c i j x u tr ∧ Skipping c s u i j := by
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

theorem traverse (e : Boundary rights c s) (env : Environment rights c s)
    (yes : active c.a.q i) (n : Nat) (cnt : j+n = c.a.q.peers) (h : Visiting c s t i j) :
    ∃ u tr, PeersRun rights c i n j t u tr ∧ Finished c s u i := by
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

end Libp2p.OnUnsubscribe.X86_64
