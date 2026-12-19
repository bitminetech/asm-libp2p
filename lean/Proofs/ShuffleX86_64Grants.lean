import Models.ShuffleX86_64Entry
import Proofs.ShuffleX86_64Child
import Proofs.ShufflePass

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem Ready.layout (p : Ready b d r f s t) :
    RandomBelow.X86_64.buffers (draw b d) r f t = (buffers b d r f s).inner := by
  unfold RandomBelow.X86_64.buffers
  rw [p.sp,p.drbg,p.dst]
  rfl

theorem Ready.call (p : Ready b d r f s t) (e : Entry b d r f s)
    : RandomBelow.X86_64.Entry (draw b d) r f t := by
  have g := e.valid
  have enough := e.available
  have align := e.aligned
  have sp : t.regs.rsp = s.regs.rsp - 40 - 8 := p.sp
  have inside : (buffers b d r f s).wrapper.Contains (b + 57) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ g.wrapper 57 (by decide : 57 < 101)
  have dc := p.stable.random g
  have bc := p.stable.below g
  have sha := p.stable.sha g
  obtain ⟨away,other,last⟩ := g.separateText _ inside
  constructor
  · rw [p.layout];exact g.inner
  · rw [p.layout];exact p.positive
  · exact p.pc
  · exact p.live
  · rw [sp,BitVec.toNat_sub,BitVec.toNat_sub]
    simp only [show (8 : Val).toNat = 8 from rfl,show (40 : Val).toNat = 40 from rfl]
    omega
  · rw [sp,BitVec.toNat_sub,BitVec.toNat_sub]
    simp only [show (8 : Val).toNat = 8 from rfl,show (40 : Val).toNat = 40 from rfl]
    omega
  · intro j hj
    have same : (byteView t.mem).cells (draw b d + word j) =
        (byteView s.mem).cells (draw b d + word j) := bc j hj
    refine Eq.trans ?_ (e.below j hj)
    change (byteView t.mem).read8 _ = (byteView s.mem).read8 _
    unfold Arm64.Memory.read8
    erw [same]
  · intro j hj
    have same : (byteView t.mem).cells (block b d r + word j) =
        (byteView s.mem).cells (block b d r + word j) := dc j hj
    refine Eq.trans ?_ (e.random j hj)
    change (byteView t.mem).read8 _ = (byteView s.mem).read8 _
    unfold Arm64.Memory.read8
    erw [same]
  · intro j hj
    have same : (byteView t.mem).cells (digest b d r f + word j) =
        (byteView s.mem).cells (digest b d r f + word j) := sha j hj
    refine Eq.trans ?_ (e.linked j hj)
    change (byteView t.mem).read8 (digest b d r f + word j) = (byteView s.mem).read8 (digest b d r f + word j)
    unfold Arm64.Memory.read8
    erw [same]
  · rw [p.layout];exact e.belowCanonical
  · rw [p.layout];exact e.randomCanonical
  · rw [p.layout];exact e.shaCanonical
  · rw [p.layout];exact e.slotCanonical
  · rw [p.layout];exact e.drbgCanonical
  · rw [p.layout];exact e.stackCanonical
  · rw [p.layout];exact e.localCanonical
  · unfold RandomBelow.X86_64.returningTo; rw [p.link];exact e.textCanonical _ inside
  · unfold RandomBelow.X86_64.returningTo
    rw [p.layout,p.link]; exact away
  · unfold RandomBelow.X86_64.returningTo
    rw [p.layout,p.link]; exact other
  · unfold RandomBelow.X86_64.returningTo
    rw [p.layout,p.link]; exact last

end Libp2p.Shuffle.X86_64
