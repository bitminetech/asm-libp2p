import Proofs.OnDisconnectARM64Invoke0
import Proofs.PeerOtherARM64Equal
import Models.OnDisconnectARM64Other

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a} {r : Round}

theorem findOther (e : Boundary c s) (env : OtherEnvironment c s before r)
    (h : Held c s t) (site : OtherSite c t)
    (prev : before (project c.a t.mem))
    (peer : t.mem.read64 (c.frame+64) = index c.a.q)
    (exclude : t.mem.read64 (c.frame+72) = word (first c.a.q)) :
    ∃ u, OtherRun c r t u ∧ At c s u (c.base+120) ∧
      u.mem = t.mem.write64 (c.frame+80) (word (other c.a.q r)) := by
  have entry := env.entry t h.frame h.live site prev peer exclude
  let u := PeerOther.ARM64.roll t (PeerOther.ARM64.callSites t r.entries.length)
  obtain ⟨_,pc,_,mem,eq,regs⟩ := PeerOther.ARM64.call_execution entry
  have run : PeerOther.ARM64.Run c.other t u (first c.a.q) c.a.q.connections r.entries := by
    rw [PeerOther.ARM64.Run,PeerOther.ARM64.events,← PeerOther.ARM64.public_observations entry]
    exact PeerOther.ARM64.observed_call entry
  obtain ⟨_,_,bound,_⟩ := PeerOther.ARM64.equal.termination _ _ _ _ _ _ entry
  rw [site.output,site.request,peer] at mem
  have raw : u.mem = poke t.mem (c.frame+80) (word (other c.a.q r)) := mem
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

end Libp2p.OnDisconnect.ARM64
