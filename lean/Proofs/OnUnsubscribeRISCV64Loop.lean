import Requirements.OnUnsubscribeRISCV64Execution
import Proofs.OnUnsubscribeRISCV64PruneCall
import Proofs.OnUnsubscribeRISCV64RemoveCall
import Proofs.OnUnsubscribeRISCV64VisitEnd
import Proofs.OnUnsubscribeRISCV64VisitTake
import Proofs.OnUnsubscribeRISCV64VisitSkip
import Proofs.OnUnsubscribeRISCV64VisitAdvance
import Proofs.OnUnsubscribeRISCV64Recover
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem onePeer (e : Boundary c p s) (env : Environment c p s)
    (yes : active c.a.q i) (h : Visiting c p s t i j) (fit : j < c.a.q.peers) :
    ∃ x u tr, Segment c.base c.caller t (moreEvents c ++ memberEvents c i j) x ∧
      Departure c p i j x u tr ∧ Skipping c p s u i j := by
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

theorem traverse (e : Boundary c p s) (env : Environment c p s)
    (yes : active c.a.q i) (n : Nat) (cnt : j+n = c.a.q.peers) (h : Visiting c p s t i j) :
    ∃ u tr, PeersRun c p i n j t u tr ∧ Finished c p s u i := by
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

end Libp2p.OnUnsubscribe.RISCV64
