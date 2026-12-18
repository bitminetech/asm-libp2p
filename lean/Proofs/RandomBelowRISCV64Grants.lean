import Models.RandomBelowRISCV64Entry
import Proofs.RandomBelowGeometry
import Proofs.RandomBelowRISCV64Child
import Proofs.RandomBelowRISCV64Loop

noncomputable section
namespace Libp2p.RandomBelow.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem Ready.layout (p : Ready b d r s t) :
    RandomBlock.RISCV64.buffers (draw b d) r t = (buffers b d r s).child := by
  unfold RandomBlock.RISCV64.buffers
  rw [p.sp,p.drbg,p.dst]
  rfl

theorem Ready.call (p : Ready b d r s t) (e : Entry b d r s m)
    (board : ScalarBoard a) (view : StateAgrees a t)
    : RandomBlock.RISCV64.Entry (draw b d) r t a := by
  have g := e.valid
  have enough := e.available
  have align := e.aligned
  have sp : t.reg 2 = s.reg 2 - 48 := p.sp
  have inside : (buffers b d r s).wrapper.Contains (b + 12) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ g.wrapper 12 (by decide : 12 < 68)
  have dc := p.stable.draw g
  have sha := p.stable.sha g
  constructor
  · exact p.pc
  · exact view
  · exact board
  · rw [sp,BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl]
    omega
  · rw [sp,BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl]
    omega
  · rw [p.layout]; exact g.child
  · rw [p.layout]; exact p.stable.pass e.access
  · intro j hj
    have eq : t.mem.cells (draw b d + RandomBlock.word j) =
        s.mem.cells (draw b d + RandomBlock.word j) := dc j hj
    refine Eq.trans ?_ (e.random j hj)
    unfold Arm64.Memory.read8
    rw [eq]
  · exact e.drawAligned
  · exact e.drawRAM
  · exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ dc).trans e.drawExec
  · exact p.stable.read _ _ e.drawRead
  · intro j hj
    have eq : t.mem.cells (digest b d r + BitVec.ofNat 64 j) =
        s.mem.cells (digest b d r + BitVec.ofNat 64 j) := sha j hj
    refine Eq.trans ?_ (e.linked j hj)
    change t.mem.read8 (digest b d r + BitVec.ofNat 64 j) = s.mem.read8 _
    unfold Arm64.Memory.read8
    rw [eq]
  · exact e.imageAligned
  · exact e.imageRAM
  · exact p.stable.read _ _ e.imageRead
  · have fit : codeEnd + 2 ≤ Crypto.RISCV64.image.size := by decide +kernel
    refine Eq.trans ?_ e.textExecute
    apply Crypto.ARM64.Imported.canExec_cells_eq
    exact fun j hj => sha j (Nat.lt_of_lt_of_le hj fit)
  · intro j hj
    have eq : t.mem.cells (digest b d r + BitVec.ofNat 64 j) =
        s.mem.cells (digest b d r + BitVec.ofNat 64 j) := sha j hj
    unfold digest at eq
    have goal := e.imageReadOnly j hj
    simp only [Arm64.Memory.perm,eq] at goal ⊢
    exact goal
  · rw [p.layout]; exact e.stackRAM
  · rw [p.drbg]; exact e.drbgRAM
  · rw [p.dst]; exact e.localRAM.prefix (by decide : 32 ≤ 48)
  · rw [p.link]
    have align := e.wrapperAligned
    have span : b.toNat + 68 ≤ 2^64 := g.wrapper
    rw [BitVec.toNat_add,show (12 : Word).toNat = 12 from rfl,Nat.mod_eq_of_lt (show b.toNat + 12 < 2^64 by omega)]
    omega
  · rw [p.layout,p.link]; exact fun hit => g.disjoint _ ⟨inside,hit⟩
  · rw [p.layout,p.link]; exact fun hit => g.code _ ⟨inside,hit⟩

end Libp2p.RandomBelow.RISCV64
