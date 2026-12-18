import Proofs.RandomBlockARM64Prefix

namespace Libp2p.RandomBlock.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



theorem progress (e : Entry b d s) :
    ∃ t, Progress b d s t 17 9 (buffers b d s).pack (buffers b d s).pack (item s 7 + 1) (item s 6) := by
  obtain ⟨t1,h1⟩ := beginPack e
  obtain ⟨t2,h2⟩ := pack1 e h1
  obtain ⟨t3,h3⟩ := pack2 e h2
  obtain ⟨t4,h4⟩ := pack3 e h3
  obtain ⟨t5,h5⟩ := pack4 e h4
  obtain ⟨t6,h6⟩ := pack5 e h5
  obtain ⟨t7,h7⟩ := pack6 e h6
  obtain ⟨t8,h8⟩ := pack7 e h7
  obtain ⟨t9,h9⟩ := pack8 e h8
  obtain ⟨t10,h10⟩ := pack9 e h9
  obtain ⟨t11,h11⟩ := pack10 e h10
  obtain ⟨t12,h12⟩ := pack11 e h11
  obtain ⟨t13,h13⟩ := pack12 e h12
  obtain ⟨t14,h14⟩ := pack13 e h13
  obtain ⟨t15,h15⟩ := pack14 e h14
  obtain ⟨t16,h16⟩ := pack15 e h15
  exact pack16 e h16

theorem keepLink (s t : State) (v pc : Word) (h : kept s t) :
    kept s ((t.writeReg64 .lr v).setPC pc) := by
  refine ⟨by simpa [Reg.lr,Reg.x30] using h.1,?_⟩
  intro i
  refine Eq.trans ?_ (h.2 i)
  interval_cases i <;> rfl

def restoredSlots (s t : State) (p : Word) :=
  t.mem.read64 (p+64) = s.readReg64 .x29 ∧ t.mem.read64 (p+72) = s.readReg64 .lr

theorem spillEntries (s : State) (p : Word) :
    (spill s p).read64 (p+64) = s.readReg64 .x29 ∧
    (spill s p).read64 (p+72) = s.readReg64 .lr := by
  unfold spill
  refine ⟨?_,store_load _ _ _⟩
  refine Eq.trans ?_ (store_load s.mem (p+64) _)
  apply cell64
  intro i
  apply write64_cells_outside
  exact distinct_lane p 8 9 (by decide) (by decide) i

theorem reach (e : Entry b d s) :
    ∃ u, Segment b d (buffers b d s) 0 s 18 u ∧ Ready b d s u ∧ kept s u ∧
      restoredSlots s u (buffers b d s).pack := by
  obtain ⟨t,h⟩ := progress e
  have st := h.changed e (by decide)
  have f := fetch_step e 17 (by decide) h.pc h.live (text e st) (by rfl)
  have eff := effect17 d t
  have mem : (retire d 17 t).mem = t.mem := by simp [eff,Reg.lr]
  refine ⟨_,.snoc h.steps f,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [eff]; change t.pc + _ = _; rw [h.pc]; rfl
  · rw [eff]; exact h.live
  · simpa [eff,Reg.lr] using h.stack
  · rw [eff]; exact h.src
  · rw [eff]; exact h.dst
  · rw [eff]; change t.pc+4 = _; rw [h.pc,BitVec.add_assoc]; rfl
  · rw [mem]; exact st
  · rw [mem,h.mem,if_pos rfl]; exact store_load _ _ _
  · rw [mem,h.mem,if_pos rfl]; exact commitPacked e.valid (packed_fill _ _ _ _)
  · rw [eff]; exact keepLink _ _ _ _ h.preserve
  · unfold restoredSlots
    rw [mem,h.mem,if_pos rfl]
    have slots := spillEntries s (buffers b d s).pack
    exact ⟨(commitLocal e.valid _ _ 64 (by change 64+8 ≤ 80; decide)).trans <|
      (cell64 (afterFill _ _ _ 64 (by decide) (by decide))).trans slots.1,
      (commitLocal e.valid _ _ 72 (by change 72+8 ≤ 80; decide)).trans <|
      (cell64 (afterFill _ _ _ 72 (by decide) (by decide))).trans slots.2⟩


end Libp2p.RandomBlock.ARM64
