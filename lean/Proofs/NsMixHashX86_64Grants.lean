import Models.NsMixHashX86_64Entry
import Proofs.NsMixHashGeometry
import Proofs.NsMixHashX86_64Call

namespace Libp2p.NsMixHash.X86_64

open Crypto.X86_64

open X86

variable {b : BitVec 64} {d : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem Ready.prepared (r : Ready b d s t) :
    Prepared (byteView s.mem) t (buffers b d s).transcript := by
  unfold Prepared
  change Packed _ _ t.regs.rdi t.regs.rsi _
  rw [r.ptr,r.key]
  exact r.packed

theorem Ready.grants (r : Ready b d s t) (e : Entry b d s) :
    Grants (sha b d) t := by
  have g := e.valid
  have input : inputRegion t 65592 = (buffers b d s).input := by
    change Crypto.Baseline.Region.mk t.regs.rdi 65592 = _
    rw [r.ptr]; rfl
  have key : outputRegion t = (buffers b d s).state := by
    change Crypto.Baseline.Region.mk t.regs.rsi 32 = _
    rw [r.key]; rfl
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
    rw [r.ptr]; exact g.transcriptAligned
  · rw [input]; exact g.transcript
  · rw [key]; exact g.key
  · rw [stack]; exact g.below
  · exact g.callee
  · rw [input,stack]; exact reverse g.childInput
  · rw [stack]; exact reverse g.childSha
  · rw [stack,key]; exact g.childKey
  · rw [key]; exact reverse g.keySha
  · rw [input,key]; exact reverse g.separate
  · exact e.shaCanonical
  · change canonical (t.mem.readSize .q t.regs.rsp) = true
    rw [r.link]
    exact e.textCanonical _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      g.wrapper 40 (by decide : 40 < 45))

end Libp2p.NsMixHash.X86_64
