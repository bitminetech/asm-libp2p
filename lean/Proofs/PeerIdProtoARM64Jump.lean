import Proofs.PeerIdProtoARM64Prefix

namespace Libp2p.PeerIdProto.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



theorem inlinePath (e : Entry b d s) (size : (count s).toNat ≤ 42) :
    ∃ u, Progress b d s u 14 7 ((buffers b d s).pack+0) 0 (item s 5) (item s 6) := by
  obtain ⟨t1,h1⟩ := beginPack e
  obtain ⟨t2,h2⟩ := pack1 e h1
  obtain ⟨t3,h3⟩ := pack2 e h2
  obtain ⟨t4,h4,flag⟩ := pack3 e h3
  obtain ⟨t5,h5⟩ := pack4 e h4 flag size
  obtain ⟨t6,h6⟩ := pack5 e h5
  obtain ⟨t7,h7⟩ := pack6 e h6
  obtain ⟨t8,h8⟩ := pack7 e h7
  obtain ⟨t9,h9⟩ := pack8 e h8
  obtain ⟨t10,h10⟩ := pack9 e h9
  obtain ⟨t11,h11⟩ := pack10 e h10
  obtain ⟨t12,h12⟩ := pack11 e h11
  obtain ⟨t13,h13⟩ := pack12 e h12
  exact pack13 e h13

theorem progress (e : Entry b d s) (size : 42 < (count s).toNat) :
    ∃ u, Long b d s u 18 1 ((buffers b d s).pack+0) (s.readReg64 .x0) tag (s.readReg64 .x10) := by
  obtain ⟨t1,h1⟩ := beginPack e
  obtain ⟨t2,h2⟩ := pack1 e h1
  obtain ⟨t3,h3⟩ := pack2 e h2
  obtain ⟨t4,h4,flag⟩ := pack3 e h3
  obtain ⟨t15,h15⟩ := pack4Long e h4 flag size
  obtain ⟨t16,h16⟩ := pack15 e h15
  obtain ⟨t17,h17⟩ := pack16 e h16
  exact pack17 e h17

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

theorem reach (e : Entry b d s) (size : 42 < (count s).toNat) :
    ∃ u, (∃ start, Segment b d (buffers b d s) 0 s 5 start ∧ Segment b d (buffers b d s) 15 start 19 u) ∧ Ready b d s u ∧ kept s u ∧
      u.mem.read64 (s.readReg64 .x1) = tag ∧ restoredSlots s u (buffers b d s).pack := by
  obtain ⟨t,h⟩ := progress e size
  have st := h.stable e (by decide)
  have f := fetch_step e 18 (by decide) h.pc h.live (text e st) (by rfl)
  have eff := effect18 d t
  have mem : (retire d 18 t).mem = t.mem := by simp [eff,Reg.lr]
  obtain ⟨start,first,rest⟩ := h.steps
  refine ⟨_,⟨start,first,.snoc rest f⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [eff]; change t.pc + _ = _; rw [h.pc]; rfl
  · rw [eff]; exact h.live
  · simpa [eff,Reg.lr] using h.stack
  · rw [eff]; exact h.src
  · rw [eff]; exact h.key
  · rw [eff]; change t.pc+4 = _; rw [h.pc,BitVec.add_assoc]; rfl
  · rw [mem]; exact st
  · rw [mem]
    apply st.packed e.valid e.header
  · rw [eff]; exact keepLink _ _ _ _ h.preserve
  · rw [mem,h.mem,fill,fill,show (8*0 : Nat) = 0 by rfl]
    simp [word,buffers,store_load]
  · unfold restoredSlots
    rw [mem,h.mem]
    have slots := spillEntries s (buffers b d s).pack
    exact ⟨(cell64 (afterFill e.valid _ _ 1 (by decide) 0 (by change 0+8 ≤ 16; decide))).trans slots.1,
      (cell64 (afterFill e.valid _ _ 1 (by decide) 8 (by change 8+8 ≤ 16; decide))).trans slots.2⟩


end Libp2p.PeerIdProto.ARM64
