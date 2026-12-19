import Proofs.QClosedARM64Invoke0
import Models.QClosedARM64Search
import Proofs.QClosedARM64Blocks
import Proofs.QClosedARM64Branch0
import Proofs.QConnOfARM64Equal

namespace Libp2p.QClosed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem carry {before : States c.a} (h : before (project c.a m)) (w : Untouched c.a m n) :
    before (project c.a n) := by
  have eq : project c.a n = project c.a m := funext fun x => w x.val x.property
  rw [eq]
  exact h

theorem invokeSearch (e : Boundary c s) (env : SearchEnvironment c s)
    (h : Held c s t) (site : SearchSite c t) (prev : Untouched c.a s.mem t.mem) :
    ∃ u, SearchRun c t u ∧ At c s u (c.base+28) ∧
      Untouched c.a s.mem u.mem ∧ u.mem.read64 (c.frame+48) = word (offset c.a.q) := by
  have en := env t h.frame h.live site (funext fun x => (prev x.val x.property).symm)

  obtain ⟨u,run,_,pc,sp,status,_,mem,same,reg⟩ := QConnOf.ARM64.executes _ _ _ en
  have control : retained u = retained t := by
    unfold retained ScoreMeshLeave.ARM64.retained
    rw [same]
  have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs same : (ambient u).vregs = (ambient t).vregs)
  have keep : kept s u := by
    refine ⟨control.trans h.keep.1,fun j lo hi => (reg j ((by decide : ∀ k : BitVec 5, 18 ≤ k.toNat → k ∉ [0#5,1#5,3#5,4#5,5#5,6#5,7#5,8#5,9#5]) j lo)).trans (h.keep.2.1 j lo hi),?_⟩
    intro j ne0 ne1
    simpa only [State.readVReg128,vectors] using h.keep.2.2 j ne0 ne1
  have post : u.mem = poke t.mem (c.frame+48) (word (offset c.a.q)) := by
    rw [mem,QConnOf.ARM64.referenceMemory,show QConnOf.ARM64.resultAddr t = c.frame+48 from site.output]
    rfl
  have frame : Same c s u.mem := by rw [post]; exact Same.writeAt e h.frame (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _
  have unchanged : Untouched c.a t.mem u.mem := by
    rw [post]; exact localUntouched e _ ⟨48,by decide,by decide,by decide,rfl⟩ _
  have write : u.mem = t.mem.write64 (c.frame+48) (word (offset c.a.q)) := by rw [post];exact writeView _ _ _
  refine ⟨u,⟨en,site,run⟩,⟨⟨status.trans h.live,frame,keep,?_⟩,pc.trans site.link,sp.trans site.stack⟩,prev.trans unchanged,?_⟩
  · rw [write]
    exact h.saved.scratch e 48 (by decide) (by decide) (by decide) _
  · rw [write,savedHere]


end Libp2p.QClosed.ARM64
