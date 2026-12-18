import Models.RandomBelowARM64Entry
import Proofs.RandomBelowGeometry
import Proofs.RandomBelowARM64Child
import Proofs.RandomBelowARM64Loop

namespace Libp2p.RandomBelow.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem Ready.layout (p : Ready b d r s t) :
    RandomBlock.ARM64.buffers (draw b d) r t = (buffers b d r s).child := by
  unfold RandomBlock.ARM64.buffers
  rw [p.sp,p.drbg,p.dst]
  rfl

theorem Ready.call (p : Ready b d r s t) (e : Entry b d r s)
    : RandomBlock.ARM64.Entry (draw b d) r t := by
  have g := e.valid
  have enough := e.available
  have align := e.aligned
  have sp : t.sp = s.sp - 64 := p.sp
  have inside : (buffers b d r s).wrapper.Contains (b + 24) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ g.wrapper 24 (by decide : 24 < 92)
  have dc := p.stable.draw g
  have sha := p.stable.sha g
  constructor
  · exact p.pc
  · exact p.live
  · rw [sp,BitVec.toNat_sub,show (64 : Word).toNat = 64 from rfl]
    omega
  · rw [sp,BitVec.toNat_sub,show (64 : Word).toNat = 64 from rfl]
    omega
  · rw [p.layout]; exact g.child
  · rw [p.layout]; exact p.stable.pass e.access
  · intro j
    obtain ⟨aligned,ex,bits⟩ := e.random j
    have same : CellsOnRange t.mem s.mem (draw b d + word (4*j.val)) 4 := by
      intro k hk
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact dc _ (by change 4*j.val + k < 84; have hj : j.val < 21 := j.isLt; omega)
    exact ⟨aligned,(canExec_cells_eq _ _ _ _ same).trans ex,
      (read32_of_cells (m := t.mem) (before := s.mem)
        (p := draw b d + word (4*j.val)) (fun k => same _ k.isLt)).trans bits⟩
  · apply codeLoaded_of_cells e.linked
    exact sha
  · rw [p.layout,p.link]; exact fun hit => g.disjoint _ ⟨inside,hit⟩
  · rw [p.layout,p.link]; exact fun hit => g.code _ ⟨inside,hit⟩

end Libp2p.RandomBelow.ARM64
