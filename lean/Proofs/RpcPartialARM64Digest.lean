import Proofs.RpcPartialARM64Invoke0
import Models.RpcPartialARM64Digest
import Proofs.HashARM64Equal
import Proofs.RpcPartialBytes

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem digestCall (e : Boundary c s) (env : DigestEnvironment c s)
    (h : Held c s t) (site : DigestSite c t) (bs : List UInt8) (lim : bs.length ≤ 256)
    (size : t.mem.read64 (c.frame+192) = word bs.length)
    (data : ∀ j < bs.length, t.mem.read8 (c.frame+208+word j) = (bs[j]?.getD 0).toBitVec) :
    ∃ u, DigestRun c bs t u ∧ At c s u (c.base+444) ∧
      u.mem = t.mem.write64 (c.frame+200) (Hash.digest bs) := by
  have entry := env bs lim t h.frame h.live site size data
  obtain ⟨u,run,post⟩ := Hash.ARM64.execute _ _ _ entry
  have raw : u.mem = poke t.mem (c.frame+200) (Hash.digest bs) := by
    rw [post.mem,Hash.ARM64.referenceMemory]
    change t.mem.write64 (t.readReg64 .x2) _ = _
    rw [site.output];rfl
  have frame : Same c s u.mem := by rw [raw];exact Same.writeAt e h.frame (.inl ⟨200,by decide,by decide,by decide,rfl⟩) _

  have same := post.kept.ambient
  have control : retained u = retained t := by
    unfold retained ScoreMeshLeave.ARM64.retained
    rw [same]
  have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs same : (ambient u).vregs = (ambient t).vregs)
  refine ⟨u,⟨entry,site,run⟩,⟨⟨post.running,frame,⟨control.trans h.keep.1,?_,?_⟩,?_⟩,
    post.returned.trans site.link,post.kept.sp.trans site.stack⟩,raw⟩
  · intro j lo hi
    apply Eq.trans _ (h.keep.2.1 j lo hi)
    apply post.kept.gpr
    simp only [List.mem_cons,List.not_mem_nil]
    intro bad
    rcases bad with h|h|h|h|h|h <;> first | contradiction | subst j; revert lo; decide
  · intro j ne0 ne1
    simpa only [State.readVReg128,vectors] using h.keep.2.2 j ne0 ne1
  · rw [raw]
    exact Slots.scratch e h.saved 200 (by decide) (by decide) (by decide) _

end Libp2p.RpcPartial.ARM64
