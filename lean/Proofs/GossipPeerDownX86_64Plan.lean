import Models.GossipPeerDownX86_64Scan
import Proofs.GossipPeerDownVisit
import Proofs.GossipPeerDownX86_64Restore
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

def Parameters (c : Call) (cell topic : Word) (a : Cpu) :=
  ptr a = cell ∧ arg a = topic ∧ a.regs.rdx = c.a.time ∧
      a.regs.rcx = c.a.scoring ∧ a.regs.rsp = (c.frame-8)

def Suitable (c : Call) (cell topic : Word) (row : Row) (tr : ChildTrace) :=
  ∀ a, Parameters c cell topic a →
    MeshRemove.X86_64.events (c.base+8896) a row.leave = tr

open MeshRemove.X86_64 (events before after inner frame count) in
theorem available (c : Call) (cell topic : Word) (row : Row) :
    ∃ tr, Suitable c cell topic row tr := by
  by_cases h : ∃ a, Parameters c cell topic a
  · obtain ⟨a,pa⟩ := h
    refine ⟨events (c.base+8896) a row.leave,?_⟩
    intro t pt
    obtain ⟨x,y,g,k,sp⟩ := pa
    obtain ⟨x',y',g',k',sp'⟩ := pt
    simp only [ptr,arg] at x y x' y'
    simp only [events,before,after,inner,frame,MeshRemove.X86_64.ptr,MeshRemove.X86_64.arg,count,
      ScoreMeshLeave.X86_64.events,x,y,g,k,sp,x',y',g',k',sp']
  · exact ⟨[],fun a ha => False.elim (h ⟨a,ha⟩)⟩

def Uniform (c : Call) (plan : Plan) :=
  ∀ cell topic row, Suitable c cell topic row (plan cell topic row)

theorem uniform (c : Call) : ∃ plan, Uniform c plan :=
  ⟨fun cell topic row => Classical.choose (available c cell topic row),
    fun cell topic row => Classical.choose_spec (available c cell topic row)⟩

end Libp2p.GossipPeerDown.X86_64
