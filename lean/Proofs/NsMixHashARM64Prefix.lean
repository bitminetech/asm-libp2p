import Proofs.NsMixHashARM64Save

namespace Libp2p.NsMixHash.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxRecDepth 3000

theorem keep29 (s t : State) (v : Word) (h : kept s t) :
    kept s (t.writeReg64 .x29 v).advancePC := by
  refine ⟨by simpa [Reg.x29] using h.1,?_⟩
  intro i
  refine Eq.trans ?_ (h.2 i)
  interval_cases i <;> simp [nonvolatile,Reg.x29]

theorem pack1 (e : Entry b d s) (h : Progress b d s t 1 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (s.readReg64 .x9) (s.readReg64 .x10)) :
    ∃ u, Progress b d s u 2 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (s.readReg64 .x9) (s.readReg64 .x10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 1 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect1 d t
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,
      Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · simpa [eff,status_sp,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.live
  · exact keep29 _ _ _ h.preserve
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.mem

theorem pack2 (e : Entry b d s) (h : Progress b d s t 2 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (s.readReg64 .x9) (s.readReg64 .x10)) :
    ∃ u, Progress b d s u 3 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 0) (item s 1) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 2 (by decide) h.pc h.live (text e st) (by
    change pair false (t.readReg64 .x1 + 0#64) = _
    rw [h.key]
    simp [touches, buffers])
  have eff := effect2 d t
    (by simpa [buffers,word,h.key] using st.keyRead e.valid e.access 0 (by decide))
    (by simpa [buffers,word,h.key] using st.keyRead e.valid e.access 8 (by decide))
  have val0 : t.mem.read64 (s.readReg64 .x1 + 0#64) = item s 0 :=
    st.value e.valid 0 (by change 0+8 ≤ 32; decide)
  have val1 : t.mem.read64 (s.readReg64 .x1 + 8#64) = item s 1 :=
    st.value e.valid 8 (by change 8+8 ≤ 32; decide)
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,
      Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · simpa [eff,status_sp,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0] using h.preserve
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,h.key,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val0
  · simpa [eff,h.key,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val1
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.mem

theorem pack3 (e : Entry b d s) (h : Progress b d s t 3 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 0) (item s 1)) :
    ∃ u, Progress b d s u 4 2 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 0) (item s 1) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 3 (by decide) h.pc h.live (text e st) (by
    change pair true (t.readReg64 .x0 + 24#64) = _
    rw [h.src]
    rfl)
  have eff := effect3 d t
    (by rw [h.src]; exact st.prefixWrite e.valid e.access 24 (by change 24+8 ≤ 65592; decide))
    (by rw [h.src,BitVec.add_assoc]; exact st.prefixWrite e.valid e.access 32 (by change 32+8 ≤ 65592; decide))
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,
      Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · simpa [eff,status_sp,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0] using h.preserve
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.src,h.lo,h.hi,BitVec.add_assoc]
    conv => rhs; rw [fill,fill]
    simp only [BitVec.add_assoc]
    rfl

theorem pack4 (e : Entry b d s) (h : Progress b d s t 4 2 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 0) (item s 1)) :
    ∃ u, Progress b d s u 5 2 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 2) (item s 3) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 4 (by decide) h.pc h.live (text e st) (by
    change pair false (t.readReg64 .x1 + 16#64) = _
    rw [h.key]
    rfl)
  have eff := effect4 d t
    (by rw [h.key]; exact st.keyRead e.valid e.access 16 (by decide))
    (by rw [h.key,BitVec.add_assoc]; exact st.keyRead e.valid e.access 24 (by decide))
  have val0 : t.mem.read64 (s.readReg64 .x1 + 16#64) = item s 2 :=
    st.value e.valid 16 (by change 16+8 ≤ 32; decide)
  have val1 : t.mem.read64 (s.readReg64 .x1 + 24#64) = item s 3 :=
    st.value e.valid 24 (by change 24+8 ≤ 32; decide)
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,
      Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · simpa [eff,status_sp,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0] using h.preserve
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,h.key,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val0
  · simpa [eff,h.key,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val1
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.mem

theorem pack5 (e : Entry b d s) (h : Progress b d s t 5 2 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 2) (item s 3)) :
    ∃ u, Progress b d s u 6 4 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 2) (item s 3) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 5 (by decide) h.pc h.live (text e st) (by
    change pair true (t.readReg64 .x0 + 40#64) = _
    rw [h.src]
    rfl)
  have eff := effect5 d t
    (by rw [h.src]; exact st.prefixWrite e.valid e.access 40 (by change 40+8 ≤ 65592; decide))
    (by rw [h.src,BitVec.add_assoc]; exact st.prefixWrite e.valid e.access 48 (by change 48+8 ≤ 65592; decide))
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,
      Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · simpa [eff,status_sp,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0] using h.preserve
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.src,h.lo,h.hi,BitVec.add_assoc]
    conv => rhs; rw [fill,fill]
    simp only [BitVec.add_assoc]
    rfl


end Libp2p.NsMixHash.ARM64
