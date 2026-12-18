import Proofs.RandomBelowARM64Grants
import Proofs.RandomBelowFrame

namespace Libp2p.RandomBelow.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

set_option linter.unusedSimpArgs false

theorem preserveText (b : Word) (d : Relocation) (m t : Memory)
    (code : loaded b d m) (same : CellsOnRange t m b 92) : loaded b d t := by
  intro i
  obtain ⟨a,ex,raw⟩ := code i
  have rel : CellsOnRange t m (b + word (4*i.val)) 4 := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (by have hi : i.val < 23 := i.isLt; omega)
  exact ⟨a,(canExec_cells_eq _ _ _ _ rel).trans ex,
    (read32_of_cells (p := b + word (4*i.val)) (fun k => rel _ k.isLt)).trans raw⟩

theorem effect0 (d : Relocation) (s : State)
    (aligned : s.spAligned = true)
    (p0 : s.mem.canWrite (s.sp + 18446744073709551600#64) 8 = true)
    (p1 : s.mem.canWrite (s.sp + 18446744073709551600#64 + 8#64) 8 = true) :
    retire d 0 s = ((s.setMem ((s.mem.write64 (s.sp + 18446744073709551600#64) (s.readReg64 .x29)).write64 (s.sp + 18446744073709551600#64 + 8#64) (s.readReg64 .lr))).writeReg64 .sp (s.sp + 18446744073709551600#64)).advancePC := by
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect1 (d : Relocation) (s : State) :
    retire d 1 s = (s.writeReg64 .x29 s.sp).advancePC := by
  simp [retire, instructions, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
    evalAddSub, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.add_comm] <;> rfl

theorem effect2 (d : Relocation) (s : State) :
    retire d 2 s = (s.writeReg64 .sp (s.sp - 48)).advancePC := by
  rw [← subtract]
  rfl

theorem effect3 (d : Relocation) (s : State)
    (aligned : s.spAligned = true)
    (p0 : s.mem.canWrite (s.sp + 32#64) 8 = true) :
    retire d 3 s = (s.setMem (s.mem.write64 (s.sp + 32#64) (s.readReg64 .x1))).advancePC := by
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, p0, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect4 (d : Relocation) (s : State) :
    retire d 4 s = (s.writeReg64 .x1 s.sp).advancePC := by
  simp [retire, instructions, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
    evalAddSub, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.add_comm] <;> rfl

theorem effect5 (d : Relocation) (s : State) :
    retire d 5 s = (s.writeReg64 .lr (s.pc+4)).setPC (s.pc + MplexHeader.ARM64.branchDisplacement d) := by
  rfl

def saved (s : State) (m : Memory) (p : Word) :=
  m.read64 (p+32) = s.readReg64 .x1 ∧ m.read64 (p+48) = s.readReg64 .x29 ∧
    m.read64 (p+56) = s.readReg64 .lr

theorem saveWords (s : State) (p : Word) :
    saved s (((s.mem.write64 (p+48) (s.readReg64 .x29)).write64 (p+56) (s.readReg64 .lr)).write64
      (p+32) (s.readReg64 .x1)) p := by
  refine ⟨RandomBlock.store_load _ _ _,(laneAfter _ _ _ 4 6 (by decide) (by decide)).trans ?_,
    (laneAfter _ _ _ 4 7 (by decide) (by decide)).trans (RandomBlock.store_load _ _ _)⟩
  refine Eq.trans ?_ (RandomBlock.store_load s.mem (p+48) _)
  apply RandomBlock.cell64
  intro j
  exact write64_cells_outside _ _ _ _ (RandomBlock.distinct_lane p 6 7 (by decide) (by decide) j)

theorem reach (e : Entry b d r s) :
    ∃ u, Segment b d (buffers b d r s) 0 s 6 u ∧ Ready b d r s u ∧ kept s u ∧
      saved s u.mem (buffers b d r s).pack := by
  let q := buffers b d r s
  have g := e.valid
  have p : q.pack = s.sp - 64 := rfl
  have base : s.sp + 18446744073709551600#64 = q.pack + 48 := by
    rw [p, BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have next : s.sp + 18446744073709551600#64 + 8#64 = q.pack + 56 := by
    rw [base,BitVec.add_assoc]; rfl
  have st := Prepared.refl q s.mem
  have first : Fetched b d q 0 s := fetch_step 0 (by decide) (by simpa [word,RandomBlock.word] using e.pc)
    e.running e.code (by
      change pair true (s.sp + 18446744073709551600#64) = pair true (q.pack+48)
      rw [base])
  have ef0 := effect0 d s ((RandomBlock.ARM64.sp_alignment s).mpr e.aligned)
    (by rw [base]; exact st.localWrite g e.access 48 (by decide : 48+8 ≤ 64))
    (by rw [next]; exact st.localWrite g e.access 56 (by decide : 56+8 ≤ 64))
  let t1 := retire d 0 s
  have seg1 : Segment b d q 0 s 1 t1 := .snoc .start first
  have mem1 : t1.mem = (s.mem.write64 (q.pack+48) (s.readReg64 .x29)).write64
      (q.pack+56) (s.readReg64 .lr) := by rw [show t1 = _ from ef0]; simp only [mem_advance,regMem,mem_set_mem,base,BitVec.add_assoc]; rfl
  have pre1 : Prepared q s.mem t1.mem := by
    rw [mem1]
    exact (st.push g 48 _ (by decide : 48+8 ≤ 64)).push g 56 _ (by decide : 56+8 ≤ 64)
  have code1 := preserveText b d _ _ e.code (pre1.text g)
  have f1 : Fetched b d q 1 t1 := fetch_step 1 (by decide)
    (by change t1.pc = b + 4#64; simp [t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30,e.pc,BitVec.add_assoc])
    (by simp [t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30,e.running])
    (by simpa [t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30] using code1) rfl
  let t2 := retire d 1 t1
  have seg2 : Segment b d q 0 s 2 t2 := .snoc seg1 f1
  have ef1 := effect1 d t1
  have f2 : Fetched b d q 2 t2 := fetch_step 2 (by decide)
    (by change t2.pc = b + 8#64; simp [t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30,e.pc,BitVec.add_assoc])
    (by simp [t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30,e.running])
    (by simpa [t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30] using code1) rfl
  let t3 := retire d 2 t2
  have seg3 : Segment b d q 0 s 3 t3 := .snoc seg2 f2
  have ef2 := effect2 d t2
  have sp3 : t3.sp = q.pack := by
    simp [t3,t2,t1,ef2,ef1,ef0,p,BitVec.sub_eq_add_neg,BitVec.add_assoc,Reg.x29]
  have src : t3.readReg64 .x1 = s.readReg64 .x1 := by
    simp [t3,t2,t1,ef2,ef1,ef0,Reg.x29,Reg.x1]
  have m3 : t3.mem = t1.mem := by simp [t3,t2,ef2,ef1,Reg.x29]
  have f3 : Fetched b d q 3 t3 := fetch_step 3 (by decide)
    (by change t3.pc = b + 12#64; simp [t3,ef2,t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30,e.pc,BitVec.add_assoc])
    (by simp [t3,ef2,t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30,e.running])
    (by simpa [t3,ef2,t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30] using code1) (by
      change [DataAccess.mk true (t3.sp + 32) 8] = _
      rw [sp3]; rfl)
  let t4 := retire d 3 t3
  have seg4 : Segment b d q 0 s 4 t4 := .snoc seg3 f3
  have ef3 := effect3 d t3 (by
    apply (RandomBlock.ARM64.sp_alignment _).mpr
    rw [sp3,p,BitVec.toNat_sub,show (64 : Word).toNat = 64 from rfl]
    have := e.aligned; have := e.available; omega) (by
    rw [sp3,m3]; exact pre1.localWrite g e.access 32 (by decide : 32+8 ≤ 64))
  have m4 : t4.mem = t1.mem.write64 (q.pack+32) (s.readReg64 .x1) := by
    simp only [t4,ef3,mem_advance,mem_set_mem,m3,sp3,src]; rfl
  have pre4 : Prepared q s.mem t4.mem := by
    rw [m4]; exact pre1.push g 32 _ (by decide : 32+8 ≤ 64)
  have code4 := preserveText b d _ _ e.code (pre4.text g)
  have f4 : Fetched b d q 4 t4 := fetch_step 4 (by decide)
    (by change t4.pc = b + 16#64; simp [t4,ef3,t3,ef2,t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30,e.pc,BitVec.add_assoc])
    (by simp [t4,ef3,t3,ef2,t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30,e.running])
    (by simpa [t4,ef3,t3,ef2,t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30] using code4) rfl
  let t5 := retire d 4 t4
  have seg5 : Segment b d q 0 s 5 t5 := .snoc seg4 f4
  have ef4 := effect4 d t4
  have f5 : Fetched b d q 5 t5 := fetch_step 5 (by decide)
    (by change t5.pc = b + 20#64; simp [t5,ef4,t4,ef3,t3,ef2,t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30,e.pc,BitVec.add_assoc])
    (by simp [t5,ef4,t4,ef3,t3,ef2,t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30,e.running])
    (by simpa [t5,ef4,t4,ef3,t3,ef2,t2,ef1,t1,ef0,Reg.x29,Reg.x1,Reg.x0,Reg.lr,Reg.x30] using code4) rfl
  let t6 := retire d 5 t5
  have seg6 : Segment b d q 0 s 6 t6 := .snoc seg5 f5
  have ef5 := effect5 d t5
  have mem6 : t6.mem = t4.mem := by simp [t6,ef5,t5,ef4,Reg.x1,Reg.lr,Reg.x30]
  refine ⟨t6,seg6,⟨?_,?_,?_,?_,?_,?_,mem6.symm ▸ pre4⟩,⟨?_,?_⟩,?_⟩
  · simp [t6,ef5,t5,ef4,t4,ef3,t3,ef2,t2,ef1,t1,ef0,e.pc,draw,Reg.x1,Reg.x29,Reg.lr,Reg.x30,BitVec.add_assoc]
  · simp [t6,ef5,t5,ef4,t4,ef3,t3,ef2,t2,ef1,t1,ef0,e.running,Reg.x1,Reg.x29,Reg.lr,Reg.x30]
  · simpa [t6,ef5,t5,ef4,t4,ef3,Reg.x1,Reg.lr,Reg.x30] using sp3
  · simp [t6,ef5,t5,ef4,t4,ef3,t3,ef2,t2,ef1,t1,ef0,Reg.x1,Reg.x0,Reg.x29,Reg.lr,Reg.x30]
  · simpa [t6,ef5,t5,ef4,t4,ef3,Reg.x1,Reg.lr,Reg.x30] using sp3
  · simp [t6,ef5,t5,ef4,t4,ef3,t3,ef2,t2,ef1,t1,ef0,e.pc,Reg.x1,Reg.x29,Reg.lr,Reg.x30,BitVec.add_assoc]
  · simp [t6,ef5,t5,ef4,t4,ef3,t3,ef2,t2,ef1,t1,ef0,Reg.x1,Reg.x29,Reg.lr,Reg.x30]
  · intro j
    rw [show t6 = _ from ef5,show t5 = _ from ef4,show t4 = _ from ef3,show t3 = _ from ef2,
        show t2 = _ from ef1,show t1 = _ from ef0]
    interval_cases j <;> rfl
  · rw [mem6,m4,mem1]
    exact saveWords _ _

end Libp2p.RandomBelow.ARM64
