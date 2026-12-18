import Proofs.NsMixHashARM64Prefix

namespace Libp2p.NsMixHash.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



theorem progress (e : Entry b d s) :
    ∃ t, Progress b d s t 6 4 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 2) (item s 3) := by
  obtain ⟨t1,h1⟩ := beginPack e
  obtain ⟨t2,h2⟩ := pack1 e h1
  obtain ⟨t3,h3⟩ := pack2 e h2
  obtain ⟨t4,h4⟩ := pack3 e h3
  obtain ⟨t5,h5⟩ := pack4 e h4
  exact pack5 e h5

theorem keepLink (s t : State) (v pc : Word) (h : kept s t) :
    kept s ((t.writeReg64 .lr v).setPC pc) := by
  refine ⟨by simpa [Reg.lr,Reg.x30] using h.1,?_⟩
  intro i
  refine Eq.trans ?_ (h.2 i)
  interval_cases i <;> rfl

def restoredSlots (s t : State) (p : Word) :=
  t.mem.read64 (p+0) = s.readReg64 .x29 ∧ t.mem.read64 (p+8) = s.readReg64 .lr

theorem spillEntries (s : State) (p : Word) :
    (spill s p).read64 (p+0) = s.readReg64 .x29 ∧
    (spill s p).read64 (p+8) = s.readReg64 .lr := by
  unfold spill
  refine ⟨?_,store_load _ _ _⟩
  refine Eq.trans ?_ (store_load s.mem (p+0) _)
  apply cell64
  intro i
  apply write64_cells_outside
  exact distinct_lane p 0 1 (by decide) (by decide) i

theorem reach (e : Entry b d s) :
    ∃ u, Segment b d (buffers b d s) 0 s 7 u ∧ Ready b d s u ∧ kept s u ∧
      restoredSlots s u (buffers b d s).pack := by
  obtain ⟨t,h⟩ := progress e
  have st := h.stable e (by decide)
  have f := fetch_step e 6 (by decide) h.pc h.live (text e st) (by rfl)
  have eff := effect6 d t
  have mem : (retire d 6 t).mem = t.mem := by simp [eff,Reg.lr]
  refine ⟨_,.snoc h.steps f,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [eff]; change t.pc + _ = _; rw [h.pc]; rfl
  · rw [eff]; exact h.live
  · simpa [eff,Reg.lr] using h.stack
  · rw [eff]; exact h.src
  · rw [eff]; exact h.key
  · rw [eff]; change t.pc+4 = _; rw [h.pc,BitVec.add_assoc]; rfl
  · rw [mem]; exact st
  · rw [mem]
    apply st.packed e.valid e.header
    rw [h.mem]; exact lanes _ _ _ _
  · rw [eff]; exact keepLink _ _ _ _ h.preserve
  · unfold restoredSlots
    rw [mem,h.mem]
    have slots := spillEntries s (buffers b d s).pack
    exact ⟨(cell64 (afterFill e.valid _ _ 0 (by change 0+8 ≤ 16; decide))).trans slots.1,
      (cell64 (afterFill e.valid _ _ 8 (by change 8+8 ≤ 16; decide))).trans slots.2⟩


end Libp2p.NsMixHash.ARM64
