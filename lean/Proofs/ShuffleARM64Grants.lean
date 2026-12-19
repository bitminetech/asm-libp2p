import Models.ShuffleARM64Entry
import Proofs.ShuffleARM64Child
import Proofs.ShufflePass

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem Ready.layout (p : Ready b d r f s t) :
    RandomBelow.ARM64.buffers (draw b d) r f t = (buffers b d r f s).inner := by
  unfold RandomBelow.ARM64.buffers
  rw [p.sp,p.drbg,p.dst]
  rfl

theorem Ready.call (p : Ready b d r f s t) (e : Entry b d r f s)
    : RandomBelow.ARM64.Entry (draw b d) r f t := by
  have g := e.valid
  have enough := e.available
  have align := e.aligned
  have sp : t.sp = s.sp - 48 := p.sp
  have inside : (buffers b d r f s).wrapper.Contains (b + 64) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ g.wrapper 64 (by decide : 64 < 112)
  have dc := p.stable.random g
  have bc := p.stable.below g
  have sha := p.stable.sha g
  obtain ⟨away,other,last⟩ := g.separateText _ inside
  constructor
  · rw [p.layout];exact g.inner
  · rw [p.layout];exact p.positive
  · exact p.pc
  · exact p.live
  · rw [sp,BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl]
    omega
  · rw [sp,BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl]
    omega
  · rw [p.layout]; exact (p.stable.pass e.access).inner
  · exact RandomBelow.ARM64.preserveText _ _ _ _ e.below bc
  · intro j
    obtain ⟨aligned,ex,bits⟩ := e.random j
    have same : CellsOnRange t.mem s.mem (block b d r + word (4*j.val)) 4 := by
      intro k hk
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact dc _ (by change 4*j.val + k < 84; have hj : j.val < 21 := j.isLt; omega)
    exact ⟨aligned,(canExec_cells_eq _ _ _ _ same).trans ex,
      (read32_of_cells (m := t.mem) (before := s.mem)
        (p := block b d r + word (4*j.val)) (fun k => same _ k.isLt)).trans bits⟩
  · apply codeLoaded_of_cells e.linked
    exact sha
  · rw [p.layout,p.link]; exact away
  · rw [p.layout,p.link]; exact other
  · rw [p.layout,p.link]; exact last

end Libp2p.Shuffle.ARM64
