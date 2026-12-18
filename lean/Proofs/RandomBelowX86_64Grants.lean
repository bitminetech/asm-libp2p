import Models.RandomBelowX86_64Entry
import Proofs.RandomBelowGeometry
import Proofs.RandomBelowX86_64Child
import Proofs.RandomBelowX86_64Loop

namespace Libp2p.RandomBelow.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem Ready.layout (p : Ready b d r s t) :
    RandomBlock.X86_64.buffers (draw b d) r t = (buffers b d r s).child := by
  unfold RandomBlock.X86_64.buffers
  rw [p.sp,p.drbg,p.dst]
  rfl

theorem Ready.call (p : Ready b d r s t) (e : Entry b d r s)
    : RandomBlock.X86_64.Entry (draw b d) r t := by
  have g := e.valid
  have enough := e.available
  have align := e.aligned
  have sp : t.regs.rsp = s.regs.rsp - 40 - 8 := p.sp
  have inside : (buffers b d r s).wrapper.Contains (b + 17) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ g.wrapper 17 (by decide : 17 < 83)
  have dc := p.stable.draw g
  have sha := p.stable.sha g
  constructor
  · exact p.pc
  · exact p.live
  · rw [sp,BitVec.toNat_sub,BitVec.toNat_sub]
    simp only [show (8 : Val).toNat = 8 from rfl,show (40 : Val).toNat = 40 from rfl]
    omega
  · rw [sp,BitVec.toNat_sub,BitVec.toNat_sub]
    simp only [show (8 : Val).toNat = 8 from rfl,show (40 : Val).toNat = 40 from rfl]
    omega
  · rw [p.layout]; exact g.child
  · intro j hj
    have same : (byteView t.mem).cells (draw b d + word j) =
        (byteView s.mem).cells (draw b d + word j) := dc j hj
    refine Eq.trans ?_ (e.random j hj)
    change (byteView t.mem).read8 _ = (byteView s.mem).read8 _
    unfold Arm64.Memory.read8
    rw [same]
  · intro j hj
    have same : (byteView t.mem).cells (digest b d r + word j) =
        (byteView s.mem).cells (digest b d r + word j) := sha j hj
    refine Eq.trans ?_ (e.linked j hj)
    change (byteView t.mem).read8 (digest b d r + word j) = (byteView s.mem).read8 (digest b d r + word j)
    unfold Arm64.Memory.read8
    rw [same]
  · rw [p.layout]; exact e.randomCanonical
  · rw [p.layout]; exact e.shaCanonical
  · rw [p.layout]
    intro a ha
    apply e.localCanonical
    change (buffers b d r s).pack.toNat ≤ a.toNat ∧ a.toNat < (buffers b d r s).pack.toNat + 32 at ha
    exact ⟨ha.1,Nat.lt_of_lt_of_le ha.2 (Nat.add_le_add_left (by decide : 32 ≤ 48) _)⟩
  · rw [p.layout]; exact e.drbgCanonical
  · rw [p.layout]; exact e.stackCanonical
  · unfold RandomBlock.X86_64.returningTo
    rw [p.link]; exact e.textCanonical _ inside
  · unfold RandomBlock.X86_64.returningTo
    rw [p.layout,p.link]; exact fun hit => g.disjoint _ ⟨inside,hit⟩
  · unfold RandomBlock.X86_64.returningTo
    rw [p.layout,p.link]; exact fun hit => g.code _ ⟨inside,hit⟩

end Libp2p.RandomBelow.X86_64
