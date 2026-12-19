import Models.ShuffleRISCV64Entry
import Proofs.ShuffleRISCV64Child
import Proofs.ShufflePass

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem Ready.layout (p : Ready b d r f s t) :
    RandomBelow.RISCV64.buffers (draw b d) r f t = (buffers b d r f s).inner := by
  unfold RandomBelow.RISCV64.buffers
  rw [p.sp,p.drbg,p.dst]
  rfl

theorem Ready.call (p : Ready b d r f s t) (e : Entry b d r f s m)
    (board : ScalarBoard a) (view : StateAgrees a t)
    : RandomBelow.RISCV64.Entry (draw b d) r f t a := by
  have g := e.valid
  have enough := e.available
  have align := e.aligned
  have sp : t.reg 2 = s.reg 2 - 48 := p.sp
  have inside : (buffers b d r f s).wrapper.Contains (b + 40) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ g.wrapper 40 (by decide : 40 < 84)
  have dc := p.stable.random g
  have bc := p.stable.below g
  have sha := p.stable.sha g
  obtain ⟨away,other,last⟩ := g.separateText _ inside
  constructor
  · rw [p.layout];exact g.inner
  · rw [p.layout];exact p.positive
  · exact p.pc
  · exact view
  · exact board
  · rw [sp,BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl]
    omega
  · rw [sp,BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl]
    omega
  · rw [p.layout]; exact (p.stable.pass e.access).inner
  · intro j hj
    have eq : t.mem.cells (draw b d + RandomBlock.word j) =
        s.mem.cells (draw b d + RandomBlock.word j) := bc j hj
    refine Eq.trans ?_ (e.below j hj)
    unfold Arm64.Memory.read8
    erw [eq]
  · exact e.belowAligned
  · exact e.belowRAM
  · exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ bc).trans e.belowExec
  · exact p.stable.read _ _ e.belowRead
  · intro j hj
    have eq : t.mem.cells (block b d r + RandomBlock.word j) =
        s.mem.cells (block b d r + RandomBlock.word j) := dc j hj
    refine Eq.trans ?_ (e.random j hj)
    unfold Arm64.Memory.read8
    erw [eq]
  · exact e.drawAligned
  · exact e.drawRAM
  · exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ dc).trans e.drawExec
  · exact p.stable.read _ _ e.drawRead
  · intro j hj
    have eq : t.mem.cells (digest b d r f + BitVec.ofNat 64 j) =
        s.mem.cells (digest b d r f + BitVec.ofNat 64 j) := sha j hj
    refine Eq.trans ?_ (e.linked j hj)
    change t.mem.read8 (digest b d r f + BitVec.ofNat 64 j) = s.mem.read8 _
    unfold Arm64.Memory.read8
    erw [eq]
  · exact e.imageAligned
  · exact e.imageRAM
  · exact p.stable.read _ _ e.imageRead
  · have fit : codeEnd + 2 ≤ Crypto.RISCV64.image.size := by decide +kernel
    refine Eq.trans ?_ e.textExecute
    apply Crypto.ARM64.Imported.canExec_cells_eq
    exact fun j hj => sha j (Nat.lt_of_lt_of_le hj fit)
  · intro j hj
    have eq : t.mem.cells (digest b d r f + BitVec.ofNat 64 j) =
        s.mem.cells (digest b d r f + BitVec.ofNat 64 j) := sha j hj
    unfold digest at eq
    have goal := e.imageReadOnly j hj
    simp only [Arm64.Memory.perm,eq] at goal ⊢
    exact goal
  · rw [p.layout]; exact e.stackRAM
  · rw [p.drbg]; exact e.drbgRAM
  · rw [p.dst]; exact e.frameRAM.prefix (by decide : 8 ≤ 48)
  · rw [p.layout]; exact e.localRAM
  · rw [p.link]
    have align := e.wrapperAligned
    have span : b.toNat + 84 ≤ 2^64 := g.wrapper
    rw [BitVec.toNat_add,show (40 : Word).toNat = 40 from rfl,Nat.mod_eq_of_lt (show b.toNat + 40 < 2^64 by omega)]
    omega
  · rw [p.layout,p.link]; exact away
  · rw [p.layout,p.link]; exact other
  · rw [p.layout,p.link]; exact last

end Libp2p.Shuffle.RISCV64
