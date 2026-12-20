import Proofs.MplexFrameARM64Setup
import Models.MplexFrameARM64Find
import Proofs.MuxFindARM64Equal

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

theorem sameStep {ev : MuxFind.ARM64.Observation}
    (h : MuxFind.ARM64.ObservedStep b s ev t)
    (g : MuxFind.ARM64.ObservedStep b s ev u) : t = u := by
  cases h with
  | retire i _ fetch _ =>
    generalize he : (s.pc,MuxFind.ARM64.accesses s MuxFind.ARM64.instructions[i.val]) = x at g
    cases g with
    | retire j _ fetch' _ =>
      rw [Option.some.inj (fetch.symm.trans fetch')]

theorem findUnique {ev : List MuxFind.ARM64.Observation}
    (h : MuxFind.ARM64.ObservedRun b s ev t)
    (g : MuxFind.ARM64.ObservedRun b s ev u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next st _ ih =>
    cases g with
    | next st' r => cases sameStep st st'; exact ih r


theorem invokeFind (e : Boundary c s) (env : FindEnvironment c s)
    (h : Held c s t) (site : FindSite c t)
    (prev : preparedState c.a s.mem (project c.a t.mem))
    (data : QueryData c.a c.frame t.mem) :
    ∃ u, FindRun c t u ∧ At c s u (c.base+152) ∧
      u.mem = t.mem.write64 (c.frame+88) (lookup c.a.q) := by
  have entry := env t h.frame h.live site prev data

  obtain ⟨u,run,_,mem,eq⟩ := MuxFind.ARM64.equal.disclosure _ _ _ entry
  obtain ⟨v,run',pc,sp,live,regs⟩ := MuxFind.ARM64.equal.abi _ _ _ entry
  cases findUnique run run'
  obtain ⟨_,_,bound,_⟩ := MuxFind.ARM64.equal.termination _ _ _ entry
  unfold MuxFind.ARM64.expected at mem
  rw [site.output] at mem
  have raw : u.mem = poke t.mem (c.frame+88) (lookup c.a.q) := mem
  have frame : Same c s u.mem := by rw [raw];exact Same.writeAt e h.frame (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have keep : kept s u := by
    refine ⟨?_,?_,?_⟩
    · apply Eq.trans _ h.keep.1
      unfold retained ScoreMeshLeave.ARM64.retained
      rw [show ambient u = ambient t from eq]
    · intro j lo hi
      refine (regs j ?_).trans (h.keep.2.1 j lo hi)
      exact (by decide : ∀ j : BitVec 5, 18 ≤ j.toNat → j ∉ ([0,1,2,3,4,5,6,7,8,9,10,11] : List (BitVec 5))) j lo
    · intro j lo hi
      have v := congrArg (fun a : State => a.readVReg128 j) eq
      exact v.trans (h.keep.2.2 j lo hi)
  refine ⟨u,⟨entry,site,data,run,bound⟩,⟨⟨live.trans h.live,frame,keep,?_⟩,pc.trans site.link,sp.trans site.stack⟩,raw⟩
  rw [raw]
  exact Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) _


end Libp2p.MplexFrame.ARM64
