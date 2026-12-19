import Proofs.ConnTeardownARM64Invoke0
import Proofs.PeerOtherARM64Equal
import Models.ConnTeardownARM64Search
import Proofs.ConnTeardownTrail

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}

theorem findOther (e : Boundary c s) (env : PeerEnvironment c s before)
    (main : primary c.a.q) (h : Held c s t) (site : SearchSite c t)
    (prev : detached c before (project c.a t.mem))
    (peer : t.mem.read64 (c.frame+64) = c.a.q.peer)
    (exclude : t.mem.read64 (c.frame+72) = word (conn c.a.q)) :
    ∃ u, SearchRun c t u ∧ At c s u (c.base+456) ∧
      u.mem = t.mem.write64 (c.frame+80) (word (alternate c.a.q)) := by
  have entry := env.entry main t h.frame h.live site prev peer exclude
  let u := PeerOther.ARM64.roll t (PeerOther.ARM64.callSites t c.a.q.entries.length)
  obtain ⟨_,pc,_,mem,eq,regs⟩ := PeerOther.ARM64.call_execution entry
  have run : PeerOther.ARM64.Run c.search t u (conn c.a.q) c.a.q.connections c.a.q.entries := by
    rw [PeerOther.ARM64.Run,PeerOther.ARM64.events,← PeerOther.ARM64.public_observations entry]
    exact PeerOther.ARM64.observed_call entry
  obtain ⟨_,_,bound,_⟩ := PeerOther.ARM64.equal.termination _ _ _ _ _ _ entry
  rw [site.output,site.request,peer] at mem
  have raw : u.mem = poke t.mem (c.frame+80) (word (alternate c.a.q)) := mem
  have frame : Same c s u.mem := by rw [raw];exact Same.writeAt e h.frame (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  have live : u.status = t.status := by have g := congrArg State.status eq;exact g
  have sp : u.sp = t.sp := by have g := congrArg State.sp eq;exact g
  have keep : kept s u := by
    refine ⟨?_,?_,?_⟩
    · apply Eq.trans _ h.keep.1
      unfold retained ScoreMeshLeave.ARM64.retained
      rw [show ambient u = ambient t from eq]
    · intro j lo hi
      refine (regs j ?_).trans (h.keep.2.1 j lo hi)
      exact (by decide : ∀ j : BitVec 5, 18 ≤ j.toNat → j ∉ ([0,3,4,5,6,7,8] : List (BitVec 5))) j lo
    · intro j lo hi
      have v := congrArg (fun a : State => a.readVReg128 j) eq
      exact v.trans (h.keep.2.2 j lo hi)
  refine ⟨u,⟨entry,site,peer,run,bound⟩,⟨⟨live.trans h.live,frame,keep,?_⟩,pc.trans site.link,sp.trans site.stack⟩,raw⟩
  rw [raw]
  exact Slots.scratch e h.saved 80 (by decide) (by decide) (by decide) _

end Libp2p.ConnTeardown.ARM64
