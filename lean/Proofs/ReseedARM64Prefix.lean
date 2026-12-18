import Proofs.ReseedARM64Save

namespace Libp2p.Reseed.ARM64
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

theorem pack1 (e : Entry b d s) (h : Progress b d s t 1 0 ((buffers b d s).pack+96) (s.readReg64 .x0) (s.readReg64 .x9) (s.readReg64 .x10)) :
    ∃ u, Progress b d s u 2 0 ((buffers b d s).pack+96) (s.readReg64 .x0) (s.readReg64 .x9) (s.readReg64 .x10) := by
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

theorem pack2 (e : Entry b d s) (h : Progress b d s t 2 0 ((buffers b d s).pack+96) (s.readReg64 .x0) (s.readReg64 .x9) (s.readReg64 .x10)) :
    ∃ u, Progress b d s u 3 0 (buffers b d s).pack (s.readReg64 .x0) (s.readReg64 .x9) (s.readReg64 .x10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 2 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect2 d t
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,
      Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · simpa [eff,status_sp,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0] using h.preserve
  · simp only [eff,sp_advance,sp_write_sp,h.stack,BitVec.add_sub_cancel]
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.mem

theorem pack3 (e : Entry b d s) (h : Progress b d s t 3 0 (buffers b d s).pack (s.readReg64 .x0) (s.readReg64 .x9) (s.readReg64 .x10)) :
    ∃ u, Progress b d s u 4 0 (buffers b d s).pack (s.readReg64 .x0) 88 (s.readReg64 .x10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 3 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect3 d t
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,
      Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · simpa [eff,status_sp,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0] using h.preserve
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simp [eff,Reg.x0,Reg.x9,Reg.x10,h.stack]
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.mem

theorem pack4 (e : Entry b d s) (h : Progress b d s t 4 0 (buffers b d s).pack (s.readReg64 .x0) 88 (s.readReg64 .x10)) :
    ∃ u, Progress b d s u 5 0 (buffers b d s).pack (s.readReg64 .x0) 88 24 := by
  have st := h.stable e (by decide)
  have f := fetch_step e 4 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect4 d t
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
  · simp [eff,Reg.x0,Reg.x9,Reg.x10,h.stack]
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.mem

theorem pack5 (e : Entry b d s) (h : Progress b d s t 5 0 (buffers b d s).pack (s.readReg64 .x0) 88 24) :
    ∃ u, Progress b d s u 6 2 (buffers b d s).pack (s.readReg64 .x0) 88 24 := by
  have st := h.stable e (by decide)
  have f := fetch_step e 5 (by decide) h.pc h.live (text e st) (by
    change pair true (t.sp + 0#64) = _
    rw [h.stack]
    simp [touches, buffers])
  have eff := effect5 d t ((sp_alignment _).mpr (by rw [h.stack]; exact e.valid.packAligned))
    (by simpa [buffers,word,h.stack] using st.localWrite e.valid e.access 0 (by change 0+8 ≤ 112; decide))
    (by simpa [buffers,word,h.stack] using st.localWrite e.valid e.access 8 (by change 8+8 ≤ 112; decide))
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
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.stack,h.lo,h.hi]
    conv => rhs; rw [fill,fill]
    simp [item,lane,word]

theorem pack6 (e : Entry b d s) (h : Progress b d s t 6 2 (buffers b d s).pack (s.readReg64 .x0) 88 24) :
    ∃ u, Progress b d s u 7 2 (buffers b d s).pack (s.readReg64 .x0) 64 24 := by
  have st := h.stable e (by decide)
  have f := fetch_step e 6 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect6 d t
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,
      Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · simpa [eff,status_sp,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0] using h.preserve
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simp [eff,Reg.x0,Reg.x9,Reg.x10,h.stack]
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.mem

theorem pack7 (e : Entry b d s) (h : Progress b d s t 7 2 (buffers b d s).pack (s.readReg64 .x0) 64 24) :
    ∃ u, Progress b d s u 8 3 (buffers b d s).pack (s.readReg64 .x0) 64 24 := by
  have st := h.stable e (by decide)
  have f := fetch_step e 7 (by decide) h.pc h.live (text e st) (by
    change [DataAccess.mk true (t.sp + 16#64) 8] = _
    rw [h.stack]
    rfl)
  have eff := effect7 d t ((sp_alignment _).mpr (by rw [h.stack]; exact e.valid.packAligned))
    (by rw [h.stack]; exact st.localWrite e.valid e.access 16 (by change 16+8 ≤ 112; decide))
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
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.stack,h.lo,h.hi,BitVec.add_assoc]
    rfl

theorem pack8 (e : Entry b d s) (h : Progress b d s t 8 3 (buffers b d s).pack (s.readReg64 .x0) 64 24) :
    ∃ u, Progress b d s u 9 3 (buffers b d s).pack (s.readReg64 .x0) (item s 3) (item s 4) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 8 (by decide) h.pc h.live (text e st) (by
    change pair false (t.readReg64 .x1 + 0#64) = _
    rw [h.key]
    simp [touches, buffers])
  have eff := effect8 d t
    (by simpa [buffers,word,h.key] using st.keyRead e.valid e.access 0 (by decide))
    (by simpa [buffers,word,h.key] using st.keyRead e.valid e.access 8 (by decide))
  have val0 : t.mem.read64 (s.readReg64 .x1 + 0#64) = item s 3 :=
    st.value e.valid.key e.valid.stackKey 0 (by change 0+8 ≤ 32; decide)
  have val1 : t.mem.read64 (s.readReg64 .x1 + 8#64) = item s 4 :=
    st.value e.valid.key e.valid.stackKey 8 (by change 8+8 ≤ 32; decide)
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

theorem pack9 (e : Entry b d s) (h : Progress b d s t 9 3 (buffers b d s).pack (s.readReg64 .x0) (item s 3) (item s 4)) :
    ∃ u, Progress b d s u 10 5 (buffers b d s).pack (s.readReg64 .x0) (item s 3) (item s 4) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 9 (by decide) h.pc h.live (text e st) (by
    change pair true (t.sp + 24#64) = _
    rw [h.stack]
    rfl)
  have eff := effect9 d t ((sp_alignment _).mpr (by rw [h.stack]; exact e.valid.packAligned))
    (by rw [h.stack]; exact st.localWrite e.valid e.access 24 (by change 24+8 ≤ 112; decide))
    (by rw [h.stack,BitVec.add_assoc]; exact st.localWrite e.valid e.access 32 (by change 32+8 ≤ 112; decide))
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
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.stack,h.lo,h.hi,BitVec.add_assoc]
    rfl

theorem pack10 (e : Entry b d s) (h : Progress b d s t 10 5 (buffers b d s).pack (s.readReg64 .x0) (item s 3) (item s 4)) :
    ∃ u, Progress b d s u 11 5 (buffers b d s).pack (s.readReg64 .x0) (item s 5) (item s 6) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 10 (by decide) h.pc h.live (text e st) (by
    change pair false (t.readReg64 .x1 + 16#64) = _
    rw [h.key]
    rfl)
  have eff := effect10 d t
    (by rw [h.key]; exact st.keyRead e.valid e.access 16 (by decide))
    (by rw [h.key,BitVec.add_assoc]; exact st.keyRead e.valid e.access 24 (by decide))
  have val0 : t.mem.read64 (s.readReg64 .x1 + 16#64) = item s 5 :=
    st.value e.valid.key e.valid.stackKey 16 (by change 16+8 ≤ 32; decide)
  have val1 : t.mem.read64 (s.readReg64 .x1 + 24#64) = item s 6 :=
    st.value e.valid.key e.valid.stackKey 24 (by change 24+8 ≤ 32; decide)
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

theorem pack11 (e : Entry b d s) (h : Progress b d s t 11 5 (buffers b d s).pack (s.readReg64 .x0) (item s 5) (item s 6)) :
    ∃ u, Progress b d s u 12 7 (buffers b d s).pack (s.readReg64 .x0) (item s 5) (item s 6) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 11 (by decide) h.pc h.live (text e st) (by
    change pair true (t.sp + 40#64) = _
    rw [h.stack]
    rfl)
  have eff := effect11 d t ((sp_alignment _).mpr (by rw [h.stack]; exact e.valid.packAligned))
    (by rw [h.stack]; exact st.localWrite e.valid e.access 40 (by change 40+8 ≤ 112; decide))
    (by rw [h.stack,BitVec.add_assoc]; exact st.localWrite e.valid e.access 48 (by change 48+8 ≤ 112; decide))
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
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.stack,h.lo,h.hi,BitVec.add_assoc]
    rfl

theorem pack12 (e : Entry b d s) (h : Progress b d s t 12 7 (buffers b d s).pack (s.readReg64 .x0) (item s 5) (item s 6)) :
    ∃ u, Progress b d s u 13 7 (buffers b d s).pack (s.readReg64 .x0) (item s 7) (item s 8) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 12 (by decide) h.pc h.live (text e st) (by
    change pair false (t.readReg64 .x0 + 0#64) = _
    rw [h.src]
    simp [touches, buffers])
  have eff := effect12 d t
    (by simpa [buffers,word,h.src] using st.inputRead e.valid e.access 0 (by decide))
    (by simpa [buffers,word,h.src] using st.inputRead e.valid e.access 8 (by decide))
  have val0 : t.mem.read64 (s.readReg64 .x0 + 0#64) = item s 7 :=
    st.value e.valid.entropy e.valid.stackEntropy 0 (by change 0+8 ≤ 32; decide)
  have val1 : t.mem.read64 (s.readReg64 .x0 + 8#64) = item s 8 :=
    st.value e.valid.entropy e.valid.stackEntropy 8 (by change 8+8 ≤ 32; decide)
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,
      Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · simpa [eff,status_sp,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0] using h.preserve
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,h.src,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val0
  · simpa [eff,h.src,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val1
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.mem

theorem pack13 (e : Entry b d s) (h : Progress b d s t 13 7 (buffers b d s).pack (s.readReg64 .x0) (item s 7) (item s 8)) :
    ∃ u, Progress b d s u 14 9 (buffers b d s).pack (s.readReg64 .x0) (item s 7) (item s 8) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 13 (by decide) h.pc h.live (text e st) (by
    change pair true (t.sp + 56#64) = _
    rw [h.stack]
    rfl)
  have eff := effect13 d t ((sp_alignment _).mpr (by rw [h.stack]; exact e.valid.packAligned))
    (by rw [h.stack]; exact st.localWrite e.valid e.access 56 (by change 56+8 ≤ 112; decide))
    (by rw [h.stack,BitVec.add_assoc]; exact st.localWrite e.valid e.access 64 (by change 64+8 ≤ 112; decide))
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
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.stack,h.lo,h.hi,BitVec.add_assoc]
    rfl

theorem pack14 (e : Entry b d s) (h : Progress b d s t 14 9 (buffers b d s).pack (s.readReg64 .x0) (item s 7) (item s 8)) :
    ∃ u, Progress b d s u 15 9 (buffers b d s).pack (s.readReg64 .x0) (item s 9) (item s 10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 14 (by decide) h.pc h.live (text e st) (by
    change pair false (t.readReg64 .x0 + 16#64) = _
    rw [h.src]
    rfl)
  have eff := effect14 d t
    (by rw [h.src]; exact st.inputRead e.valid e.access 16 (by decide))
    (by rw [h.src,BitVec.add_assoc]; exact st.inputRead e.valid e.access 24 (by decide))
  have val0 : t.mem.read64 (s.readReg64 .x0 + 16#64) = item s 9 :=
    st.value e.valid.entropy e.valid.stackEntropy 16 (by change 16+8 ≤ 32; decide)
  have val1 : t.mem.read64 (s.readReg64 .x0 + 24#64) = item s 10 :=
    st.value e.valid.entropy e.valid.stackEntropy 24 (by change 24+8 ≤ 32; decide)
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,
      Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · simpa [eff,status_sp,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0] using h.preserve
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,h.src,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val0
  · simpa [eff,h.src,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val1
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.mem

theorem pack15 (e : Entry b d s) (h : Progress b d s t 15 9 (buffers b d s).pack (s.readReg64 .x0) (item s 9) (item s 10)) :
    ∃ u, Progress b d s u 16 11 (buffers b d s).pack (s.readReg64 .x0) (item s 9) (item s 10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 15 (by decide) h.pc h.live (text e st) (by
    change pair true (t.sp + 72#64) = _
    rw [h.stack]
    rfl)
  have eff := effect15 d t ((sp_alignment _).mpr (by rw [h.stack]; exact e.valid.packAligned))
    (by rw [h.stack]; exact st.localWrite e.valid e.access 72 (by change 72+8 ≤ 112; decide))
    (by rw [h.stack,BitVec.add_assoc]; exact st.localWrite e.valid e.access 80 (by change 80+8 ≤ 112; decide))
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
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.stack,h.lo,h.hi,BitVec.add_assoc]
    rfl

theorem pack16 (e : Entry b d s) (h : Progress b d s t 16 11 (buffers b d s).pack (s.readReg64 .x0) (item s 9) (item s 10)) :
    ∃ u, Progress b d s u 17 11 (buffers b d s).pack (buffers b d s).pack (item s 9) (item s 10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 16 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect16 d t
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,
      Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · simpa [eff,status_sp,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0] using h.preserve
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simp [eff,Reg.x0,Reg.x9,Reg.x10,h.stack]
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0] using h.mem


end Libp2p.Reseed.ARM64
