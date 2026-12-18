import Proofs.PeerIdProtoARM64Save

namespace Libp2p.PeerIdProto.ARM64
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

structure Long (b : Word) (d : Relocation) (s t : State) (i n : Nat) (sp x y z : Word) : Prop where
  steps : ∃ start, Segment b d (buffers b d s) 0 s 5 start ∧ Segment b d (buffers b d s) 15 start i t
  pc : t.pc = b + word (4*i)
  live : t.status = .Running
  preserve : kept s t
  stack : t.sp = sp
  key : t.readReg64 .x1 = if i = 18 then s.readReg64 .x1 + 8 else s.readReg64 .x1
  src : t.readReg64 .x0 = x
  lo : t.readReg64 .x9 = y
  hi : t.readReg64 .x10 = z
  mem : t.mem = fill (fun _ => tag) (buffers b d s).dst (spill s (buffers b d s).pack) n

theorem Long.stable {i n : Nat} {p x y z : Word} (h : Long b d s t i n p x y z)
    (e : Entry b d s) (ok : n ≤ 7) : Stable (buffers b d s) s.mem t.mem := by
  rw [h.mem]
  exact (savedMem e).fillStable e.valid _ n ok

def count (s : State) := s.mem.read64 (s.readReg64 .x0 + 16)

theorem pack2 (e : Entry b d s) (h : Progress b d s t 2 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (s.readReg64 .x9) (s.readReg64 .x10)) :
    ∃ u, Progress b d s u 3 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (count s) (s.readReg64 .x10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 2 (by decide) h.pc h.live (text e st) (by
    change [DataAccess.mk false (t.readReg64 .x0 + 16#64) 8] = _
    rw [h.src]; rfl)
  have eff := effect2 d t
    (by rw [h.src]; exact st.inputRead e.valid e.access 16 (by decide))
  have val0 : t.mem.read64 (s.readReg64 .x0 + 16#64) = count s :=
    st.value e.valid 16 (by decide)
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,h.src,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val0
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0,Reg.x1] using h.mem

theorem pack3 (e : Entry b d s) (h : Progress b d s t 3 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (count s) (s.readReg64 .x10)) :
    ∃ u, Progress b d s u 4 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (count s) (s.readReg64 .x10) ∧ ConditionHolds .HI u.pstate = decide (42 < (count s).toNat) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 3 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect3 d t
  refine ⟨_,⟨.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [eff]; change t.pc + 4 = _; rw [h.pc,BitVec.add_assoc]; rfl
  · rw [eff]; exact h.live
  · rw [eff]; exact h.preserve
  · rw [eff]; exact h.stack
  · rw [eff]; exact h.key
  · rw [eff]; exact h.src
  · rw [eff]; exact h.lo
  · rw [eff]; exact h.hi
  · rw [eff]; exact h.mem
  · rw [eff]; change ConditionHolds .HI (compare64 (t.readReg64 .x9) 42) = _
    rw [hi64,h.lo]; rfl

theorem pack4 (e : Entry b d s) (h : Progress b d s t 4 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (count s) (s.readReg64 .x10))
    (flag : ConditionHolds .HI t.pstate = decide (42 < (count s).toNat)) (len : (count s).toNat ≤ 42) :
    ∃ u, Progress b d s u 5 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (count s) (s.readReg64 .x10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 4 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect4 d t
  rw [flag,if_neg (by simp; omega)] at eff
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eff]; change t.pc + 4 = _; rw [h.pc,BitVec.add_assoc]; rfl
  · rw [eff]; exact h.live
  · rw [eff]; exact h.preserve
  · rw [eff]; exact h.stack
  · rw [eff]; exact h.key
  · rw [eff]; exact h.src
  · rw [eff]; exact h.lo
  · rw [eff]; exact h.hi
  · rw [eff]; exact h.mem

theorem pack5 (e : Entry b d s) (h : Progress b d s t 5 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (count s) (s.readReg64 .x10)) :
    ∃ u, Progress b d s u 6 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 0) (s.readReg64 .x10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 5 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect5 d t
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simp [eff,Reg.x0,Reg.x1,Reg.x9,h.lo,h.key]; try rfl
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0,Reg.x1] using h.mem

theorem pack6 (e : Entry b d s) (h : Progress b d s t 6 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 0) (s.readReg64 .x10)) :
    ∃ u, Progress b d s u 7 1 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 0) (s.readReg64 .x10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 6 (by decide) h.pc h.live (text e st) (by
    change [DataAccess.mk true (t.readReg64 .x1 + 0#64) 8] = _
    rw [h.key]; simp [touches,buffers])
  have eff := effect6 d t
    (by rw [h.key]; simpa [buffers,word] using st.prefixWrite e.valid e.access 0 (by decide))
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.key,h.lo,fill,buffers,word]; simp

theorem pack7 (e : Entry b d s) (h : Progress b d s t 7 1 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 0) (s.readReg64 .x10)) :
    ∃ u, Progress b d s u 8 1 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 1) (item s 2) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 7 (by decide) h.pc h.live (text e st) (by
    change pair false (t.readReg64 .x0 + 24#64) = _
    rw [h.src]; rfl)
  have eff := effect7 d t
    (by rw [h.src]; exact st.inputRead e.valid e.access 24 (by decide))
    (by rw [h.src,BitVec.add_assoc]; exact st.inputRead e.valid e.access 32 (by decide))
  have val0 : t.mem.read64 (s.readReg64 .x0 + 24#64) = item s 1 :=
    st.value e.valid 24 (by decide)
  have val1 : t.mem.read64 (s.readReg64 .x0 + 32#64) = item s 2 :=
    st.value e.valid 32 (by decide)
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,h.src,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val0
  · simpa [eff,h.src,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val1
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0,Reg.x1] using h.mem

theorem pack8 (e : Entry b d s) (h : Progress b d s t 8 1 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 1) (item s 2)) :
    ∃ u, Progress b d s u 9 3 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 1) (item s 2) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 8 (by decide) h.pc h.live (text e st) (by
    change pair true (t.readReg64 .x1 + 8#64) = _
    rw [h.key]; rfl)
  have eff := effect8 d t
    (by rw [h.key]; exact st.prefixWrite e.valid e.access 8 (by decide))
    (by rw [h.key,BitVec.add_assoc]; exact st.prefixWrite e.valid e.access 16 (by decide))
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.key,h.lo,h.hi,BitVec.add_assoc]
    conv => rhs; rw [fill,fill]
    try simp only [BitVec.add_assoc]
    try rfl

theorem pack9 (e : Entry b d s) (h : Progress b d s t 9 3 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 1) (item s 2)) :
    ∃ u, Progress b d s u 10 3 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 3) (item s 4) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 9 (by decide) h.pc h.live (text e st) (by
    change pair false (t.readReg64 .x0 + 40#64) = _
    rw [h.src]; rfl)
  have eff := effect9 d t
    (by rw [h.src]; exact st.inputRead e.valid e.access 40 (by decide))
    (by rw [h.src,BitVec.add_assoc]; exact st.inputRead e.valid e.access 48 (by decide))
  have val0 : t.mem.read64 (s.readReg64 .x0 + 40#64) = item s 3 :=
    st.value e.valid 40 (by decide)
  have val1 : t.mem.read64 (s.readReg64 .x0 + 48#64) = item s 4 :=
    st.value e.valid 48 (by decide)
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,h.src,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val0
  · simpa [eff,h.src,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val1
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0,Reg.x1] using h.mem

theorem pack10 (e : Entry b d s) (h : Progress b d s t 10 3 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 3) (item s 4)) :
    ∃ u, Progress b d s u 11 5 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 3) (item s 4) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 10 (by decide) h.pc h.live (text e st) (by
    change pair true (t.readReg64 .x1 + 24#64) = _
    rw [h.key]; rfl)
  have eff := effect10 d t
    (by rw [h.key]; exact st.prefixWrite e.valid e.access 24 (by decide))
    (by rw [h.key,BitVec.add_assoc]; exact st.prefixWrite e.valid e.access 32 (by decide))
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.key,h.lo,h.hi,BitVec.add_assoc]
    conv => rhs; rw [fill,fill]
    try simp only [BitVec.add_assoc]
    try rfl

theorem pack11 (e : Entry b d s) (h : Progress b d s t 11 5 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 3) (item s 4)) :
    ∃ u, Progress b d s u 12 5 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 5) (item s 6) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 11 (by decide) h.pc h.live (text e st) (by
    change pair false (t.readReg64 .x0 + 56#64) = _
    rw [h.src]; rfl)
  have eff := effect11 d t
    (by rw [h.src]; exact st.inputRead e.valid e.access 56 (by decide))
    (by rw [h.src,BitVec.add_assoc]; exact st.inputRead e.valid e.access 64 (by decide))
  have val0 : t.mem.read64 (s.readReg64 .x0 + 56#64) = item s 5 :=
    st.value e.valid 56 (by decide)
  have val1 : t.mem.read64 (s.readReg64 .x0 + 64#64) = item s 6 :=
    st.value e.valid 64 (by decide)
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,h.src,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val0
  · simpa [eff,h.src,Reg.x9,Reg.x10,Reg.x1,Reg.x0,BitVec.add_assoc] using val1
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0,Reg.x1] using h.mem

theorem pack12 (e : Entry b d s) (h : Progress b d s t 12 5 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 5) (item s 6)) :
    ∃ u, Progress b d s u 13 7 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 5) (item s 6) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 12 (by decide) h.pc h.live (text e st) (by
    change pair true (t.readReg64 .x1 + 40#64) = _
    rw [h.key]; rfl)
  have eff := effect12 d t
    (by rw [h.key]; exact st.prefixWrite e.valid e.access 40 (by decide))
    (by rw [h.key,BitVec.add_assoc]; exact st.prefixWrite e.valid e.access 48 (by decide))
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.key,h.lo,h.hi,BitVec.add_assoc]
    conv => rhs; rw [fill,fill]
    try simp only [BitVec.add_assoc]
    try rfl

theorem pack13 (e : Entry b d s) (h : Progress b d s t 13 7 ((buffers b d s).pack+0) (s.readReg64 .x0) (item s 5) (item s 6)) :
    ∃ u, Progress b d s u 14 7 ((buffers b d s).pack+0) 0 (item s 5) (item s 6) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 13 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect13 d t
  refine ⟨_,.snoc h.steps f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simp [eff,Reg.x0,Reg.x1,Reg.x9,h.lo,h.key]; try rfl
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0,Reg.x1] using h.mem

theorem pack4Long (e : Entry b d s) (h : Progress b d s t 4 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (count s) (s.readReg64 .x10))
    (flag : ConditionHolds .HI t.pstate = decide (42 < (count s).toNat)) (len : 42 < (count s).toNat) :
    ∃ u, Long b d s u 15 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (count s) (s.readReg64 .x10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 4 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect4 d t
  rw [flag,if_pos (by simp; omega)] at eff
  refine ⟨_,⟨_,.snoc h.steps f,.start⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eff]; change t.pc + 44 = _; rw [h.pc,BitVec.add_assoc]; rfl
  · rw [eff]; exact h.live
  · rw [eff]; exact h.preserve
  · rw [eff]; exact h.stack
  · rw [eff]; exact h.key
  · rw [eff]; exact h.src
  · rw [eff]; exact h.lo
  · rw [eff]; exact h.hi
  · rw [eff]; exact h.mem

theorem pack15 (e : Entry b d s) (h : Long b d s t 15 0 ((buffers b d s).pack+0) (s.readReg64 .x0) (count s) (s.readReg64 .x10)) :
    ∃ u, Long b d s u 16 0 ((buffers b d s).pack+0) (s.readReg64 .x0) tag (s.readReg64 .x10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 15 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect15 d t
  obtain ⟨start,first,rest⟩ := h.steps
  refine ⟨_,⟨_,first,.snoc rest f⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simp [eff,Reg.x0,Reg.x1,Reg.x9,h.lo,h.key]; try rfl
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0,Reg.x1] using h.mem

theorem pack16 (e : Entry b d s) (h : Long b d s t 16 0 ((buffers b d s).pack+0) (s.readReg64 .x0) tag (s.readReg64 .x10)) :
    ∃ u, Long b d s u 17 1 ((buffers b d s).pack+0) (s.readReg64 .x0) tag (s.readReg64 .x10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 16 (by decide) h.pc h.live (text e st) (by
    change [DataAccess.mk true (t.readReg64 .x1 + 0#64) 8] = _
    rw [h.key]; simp [touches,buffers])
  have eff := effect16 d t
    (by rw [h.key]; simpa [buffers,word] using st.prefixWrite e.valid e.access 0 (by decide))
  obtain ⟨start,first,rest⟩ := h.steps
  refine ⟨_,⟨_,first,.snoc rest f⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.key
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simp only [eff,mem_advance,mem_set_mem,h.mem,h.key,h.lo,fill,buffers,word]; simp

theorem pack17 (e : Entry b d s) (h : Long b d s t 17 1 ((buffers b d s).pack+0) (s.readReg64 .x0) tag (s.readReg64 .x10)) :
    ∃ u, Long b d s u 18 1 ((buffers b d s).pack+0) (s.readReg64 .x0) tag (s.readReg64 .x10) := by
  have st := h.stable e (by decide)
  have f := fetch_step e 17 (by decide) h.pc h.live (text e st) (by
    rfl)
  have eff := effect17 d t
  obtain ⟨start,first,rest⟩ := h.steps
  refine ⟨_,⟨_,first,.snoc rest f⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [eff,pc_advance,pc_write_sp,pc_write_gpr,pc_set_mem,Reg.x9,Reg.x10,Reg.x0,Reg.x1,Reg.x29,h.pc,BitVec.add_assoc]
    rfl
  · rw [eff]; exact h.live
  · simpa [eff,kept,Reg.x9,Reg.x10,Reg.x0,Reg.x1] using h.preserve
  · rw [eff]; exact h.stack
  · simp [eff,Reg.x0,Reg.x1,Reg.x9,h.lo,h.key]; try rfl
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.src
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.lo
  · simpa [eff,Reg.x9,Reg.x10,Reg.x1,Reg.x0,Reg.x29] using h.hi
  · simpa [eff,Reg.x9,Reg.x10,Reg.x29,Reg.x0,Reg.x1] using h.mem


end Libp2p.PeerIdProto.ARM64
