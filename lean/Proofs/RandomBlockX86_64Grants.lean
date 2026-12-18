import Models.RandomBlockX86_64Entry
import Proofs.RandomBlockGeometry
import Proofs.RandomBlockX86_64Call

namespace Libp2p.RandomBlock.X86_64

open Crypto.X86_64

open X86

variable {b : BitVec 64} {d : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem Ready.prepared (r : Ready b d s t) :
    Prepared (byteView s.mem) t (buffers b d s).drbg := by
  unfold Prepared
  change Packed _ _ t.regs.rdi _
  rw [r.ptr]
  exact r.packed

theorem Ready.grants (r : Ready b d s t) (e : Entry b d s) :
    Grants (sha b d) t := by
  have g := e.valid
  have input : inputRegion t 64 = (buffers b d s).temporary := by
    change Crypto.Baseline.Region.mk t.regs.rdi 64 = _
    rw [r.ptr]; rfl
  have dst : outputRegion t = (buffers b d s).state := by
    change Crypto.Baseline.Region.mk t.regs.rsi 32 = _
    rw [r.dst]; rfl
  have stack : stackRegion t = (buffers b d s).child := by
    change Crypto.Baseline.Region.mk (t.regs.rsp - 504) 512 = _
    rw [r.sp]
    change Crypto.Baseline.Region.mk ((buffers b d s).pack - 8 - 504) 512 =
      Crypto.Baseline.Region.mk ((buffers b d s).pack - 512) 512
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  constructor
  · exact r.live
  · exact r.pc
  · intro j hj
    have cell := r.stable.frame _ (g.outside g.callee g.stackSha j hj) (g.away g.callee g.inputSha j hj)
    change (byteView t.mem).cells (sha b d + word j) = (byteView s.mem).cells (sha b d + word j) at cell
    have same : (byteView t.mem).read8 (sha b d + word j) =
        (byteView s.mem).read8 (sha b d + word j) := by
      unfold Arm64.Memory.read8
      rw [cell]
    exact same.trans (e.linked j hj)
  · change t.regs.rsp.toNat % 16 = 8
    rw [r.sp, BitVec.toNat_sub]
    have := g.packAligned
    have lo : 512 ≤ (buffers b d s).pack.toNat := g.low
    rw [show (8 : Val).toNat = 8 from rfl]
    omega
  · change t.regs.rdi.toNat % 8 = 0
    rw [r.ptr]
    have := g.packAligned
    omega
  · rw [input]; exact g.temp
  · rw [dst]; exact g.dst
  · rw [stack]; exact g.below
  · exact g.callee
  · rw [input,stack]; exact reverse g.belowTemp
  · rw [stack]; exact reverse g.childSha
  · rw [stack,dst]; exact g.childDst
  · rw [dst]; exact reverse g.dstSha
  · rw [input,dst]; exact g.tempDst
  · exact e.shaCanonical
  · change canonical (t.mem.readSize .q t.regs.rsp) = true
    rw [r.link]
    exact e.textCanonical _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      g.wrapper 90 (by decide : 90 < 95))

end Libp2p.RandomBlock.X86_64
