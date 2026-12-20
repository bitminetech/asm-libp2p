import Proofs.MplexFrameARM64Setup
import Proofs.MplexFrameARM64Invoke1
import Models.MplexFrameARM64Index
import Proofs.StreamIndexARM64Equal

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem invokeIndex (e : Boundary c s) (env : IndexEnvironment c s)
    (h : Held c s t) (site : SlotIndexSite c t)
    (prev : preparedState c.a s.mem (project c.a t.mem))
    (key : t.mem.read64 (c.frame+88) = lookup c.a.q) :
    ∃ u, IndexRun c t u ∧ At c s u (c.base+296) ∧
      u.mem = t.mem.write64 (c.frame+96) (index c.a.q) := by
  obtain ⟨entry,table⟩ := env t h.frame h.live site prev key
  obtain ⟨u,_,run,_,pc,sp,live,_,mem,eq,regs⟩ := StreamIndex.ARM64.executes _ _ entry
  change (t.mem.read64 (c.a.state+1312)).toNat = c.a.q.stream.streams.offset at table
  have value : StreamIndex.ARM64.resultIndex t = index c.a.q := by
    unfold StreamIndex.ARM64.resultIndex StreamIndex.ARM64.tableStart StreamIndex.ARM64.inputOffset StreamIndex.ARM64.tableField
    rw [site.state,site.request]
    change word (StreamIndex.slotIndex (peek t.mem (c.a.state+1312)).toNat (peek t.mem (c.frame+88)).toNat) = _
    rw [readView,readView]
    change word (StreamIndex.slotIndex (t.mem.read64 (c.a.state+1312)).toNat (t.mem.read64 (c.frame+88)).toNat) = _
    rw [key,table]
    rfl
  unfold StreamIndex.ARM64.referenceMemory at mem
  change u.mem = poke t.mem (t.readReg64 .x2) (StreamIndex.ARM64.resultIndex t) at mem
  rw [site.output,value] at mem
  have raw : u.mem = poke t.mem (c.frame+96) (index c.a.q) := mem
  have frame : Same c s u.mem := by rw [raw];exact Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  have keep : kept s u := by
    refine ⟨?_,?_,?_⟩
    · apply Eq.trans _ h.keep.1
      unfold retained ScoreMeshLeave.ARM64.retained
      rw [show ambient u = ambient t from eq]
    · intro j lo hi
      refine (regs j ?_).trans (h.keep.2.1 j lo hi)
      exact (by decide : ∀ j : BitVec 5, 18 ≤ j.toNat → j ∉ ([0,1,3] : List (BitVec 5))) j lo
    · intro j lo hi
      have v := congrArg (fun a : State => a.readVReg128 j) eq
      exact v.trans (h.keep.2.2 j lo hi)
  refine ⟨u,⟨entry,site,key,run⟩,⟨⟨live.trans h.live,frame,keep,?_⟩,pc.trans site.link,sp.trans site.stack⟩,raw⟩
  rw [raw]
  exact Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) _



end Libp2p.MplexFrame.ARM64
