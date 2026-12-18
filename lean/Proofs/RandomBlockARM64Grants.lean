import Models.RandomBlockARM64Entry
import Proofs.RandomBlockGeometry
import Proofs.RandomBlockARM64Call

namespace Libp2p.RandomBlock.ARM64

open Crypto.ARM64.Imported

open Arm64

variable {b : BitVec 64} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem Ready.prepared (r : Ready b d s t) :
    Prepared s.mem t (buffers b d s).drbg := by
  unfold Prepared
  rw [r.ptr]
  exact r.packed

theorem Ready.grants (r : Ready b d s t) (e : Entry b d s) :
    Grants (sha b d) t := by
  have g := e.valid
  have input : callerInput t 64 = (buffers b d s).temporary := by
    unfold callerInput
    rw [r.ptr]; rfl
  have dst : callerOutput t = (buffers b d s).state := by
    unfold callerOutput
    rw [r.dst]; rfl
  have stack : callerStack t = (buffers b d s).child := by
    unfold callerStack entryStack
    rw [r.sp]; rfl
  constructor
  · rw [r.ptr]
    have := g.packAligned
    omega
  · rw [r.dst]; exact g.dstAligned
  · rw [r.sp]; exact g.packAligned
  · rw [r.sp]; exact g.low
  · rw [input]; exact g.temp
  · rw [dst]; exact g.dst
  · rw [stack]; exact g.below
  · exact g.callee
  · rw [dst,input]; exact reverse g.tempDst
  · rw [dst,stack]; exact reverse g.childDst
  · rw [dst]; exact g.dstSha
  · rw [stack,input]; exact g.belowTemp
  · rw [stack]; exact g.childSha
  · rw [input]
    exact fun a ha => r.stable.read _ _ (e.access.stackRead a (g.inTemp a ha))
  · rw [stack]
    exact fun a ha => r.stable.read _ _ (e.access.stackRead a (g.inChild a ha))
  · rw [stack]
    exact fun a ha => (r.stable.write _ _).trans (e.access.stackWrite a (g.inChild a ha))
  · rw [dst]
    exact fun a ha => (r.stable.write _ _).trans (e.access.dstWrite a ha)
  · exact r.pc
  · exact r.running
  · apply codeLoaded_of_cells e.linked
    intro j hj
    have size : (program (sha b d)).code.length = 896 := by rfl
    rw [size] at hj
    exact r.stable.frame _ (g.outside g.callee g.stackSha j hj) (g.away g.callee g.inputSha j hj)

end Libp2p.RandomBlock.ARM64
