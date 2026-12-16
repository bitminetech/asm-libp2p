import Proofs.ScoreDuplicateARM64Writes
import Proofs.ScoreDuplicateARM64Calls
import Proofs.ScoreDuplicateARM64Return
namespace Libp2p.ScoreDuplicate.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem deliveryResume (h : Held s u)
    (atSite : AtCall s u (b-224) (b+128) (ptr s) (frame s+40) (accepted s q))
    (abi : ScoreDelivery.ARM64.ABI u t) : Resume s t (b+128) := by
  obtain ⟨pc,sp,run,_,regs,vec⟩ := abi
  have vecs := congrArg State.vregs h.2.1
  change u.vregs = s.vregs at vecs
  refine ⟨pc.trans atSite.ret,run.trans atSite.running,sp.trans atSite.sp,
    fun j hj a b c => (regs j hj).trans (h.2.2 j hj a b c),?_⟩
  intro j a b c
  exact (vec j a b c).trans (by simp [State.readVReg128,vecs])

theorem invalidResume (h : Held s u)
    (atSite : AtCall s u (b+14336) (b+156) (ptr s) (frame s+40) (rejected s q))
    (abi : ScoreInvalid.ARM64.ABI (b+14336) u t (reject q)) : Resume s t (b+156) := by
  unfold ScoreInvalid.ARM64.ABI at abi
  split at abi
  · obtain ⟨pc,sp,run,w,ready,regs,vec⟩ := abi
    obtain ⟨_,_,_,_,_,_,_,amb,kept⟩ := ready
    have vecs := congrArg State.vregs (amb.trans h.2.1)
    change w.vregs = s.vregs at vecs
    refine ⟨pc.trans atSite.ret,run.trans atSite.running,sp.trans atSite.sp,?_,?_⟩
    · intro j hj a b c
      have g := regs j (by intro x; subst j; revert hj; decide) (by intro x; subst j; revert hj; decide)
      exact g.trans ((kept j hj).trans (h.2.2 j hj a b c))
    · intro j a b _
      exact (vec j a b).trans (by simp [State.readVReg128,vecs])
  · obtain ⟨pc,amb,regs⟩ := abi
    have vecs := congrArg State.vregs (amb.trans h.2.1)
    change t.vregs = s.vregs at vecs
    exact ⟨pc.trans atSite.ret,(congrArg State.status amb).trans atSite.running,
      (congrArg State.sp amb).trans atSite.sp,fun j hj a b c => (regs j hj).trans (h.2.2 j hj a b c),
      by simp [Vectors,State.readVReg128,vecs]⟩

end Libp2p.ScoreDuplicate.ARM64
