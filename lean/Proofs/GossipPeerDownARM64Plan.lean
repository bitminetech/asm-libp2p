import Models.GossipPeerDownARM64Scan
import Proofs.GossipPeerDownVisit
import Proofs.GossipPeerDownARM64Restore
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

def Parameters (c : Call) (cell topic : Word) (a : State) :=
  ptr a = cell ∧ arg a = topic ∧ a.readReg64 .x2 = c.a.time ∧
      a.readReg64 .x3 = c.a.scoring ∧ a.sp = c.frame

def Suitable (c : Call) (cell topic : Word) (row : Row) (tr : ChildTrace) :=
  ∀ a, Parameters c cell topic a →
    MeshRemove.ARM64.events (c.base+7904) a row.leave = tr

open MeshRemove.ARM64 (events before after inner frame count) in
theorem available (c : Call) (cell topic : Word) (row : Row) :
    ∃ tr, Suitable c cell topic row tr := by
  by_cases h : ∃ a, Parameters c cell topic a
  · obtain ⟨a,pa⟩ := h
    refine ⟨events (c.base+7904) a row.leave,?_⟩
    intro t pt
    obtain ⟨x,y,g,k,sp⟩ := pa
    obtain ⟨x',y',g',k',sp'⟩ := pt
    simp only [ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg] at x y x' y'
    simp only [events,before,after,inner,frame,MeshRemove.ARM64.ptr,MeshRemove.ARM64.arg,count,
      HeapFree.ARM64.ptr,HeapFree.ARM64.arg,ScoreMeshLeave.ARM64.events,x,y,g,k,sp,x',y',g',k',sp']
  · exact ⟨[],fun a ha => False.elim (h ⟨a,ha⟩)⟩

def Uniform (c : Call) (plan : Plan) :=
  ∀ cell topic row, Suitable c cell topic row (plan cell topic row)

theorem uniform (c : Call) : ∃ plan, Uniform c plan :=
  ⟨fun cell topic row => Classical.choose (available c cell topic row),
    fun cell topic row => Classical.choose_spec (available c cell topic row)⟩

end Libp2p.GossipPeerDown.ARM64
