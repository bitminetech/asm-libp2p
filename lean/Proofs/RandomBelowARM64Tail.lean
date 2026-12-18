import Proofs.RandomBelowARM64Setup
import Proofs.RandomBelowStore

namespace Libp2p.RandomBelow.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

set_option linter.unusedSimpArgs false

theorem effect19 (d : Relocation) (s : State)
    (p : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    retire d 19 s = (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x4))).advancePC := by
  simp [State.readReg64] at p
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect20 (d : Relocation) (s : State) :
    retire d 20 s = (s.writeReg64 .sp (s.sp + 48)).advancePC := by
  simp [retire, instructions, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
    evalAddSub, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.add_comm] <;> rfl

theorem effect21 (d : Relocation) (s : State)
    (aligned : s.spAligned = true)
    (p0 : s.mem.canRead (s.sp) 8 = true)
    (p1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    retire d 21 s = (((s.writeReg64 .sp (s.sp + 16#64)).writeReg64 .x29 (s.mem.read64 (s.sp))).writeReg64 .lr (s.mem.read64 (s.sp + 8#64))).advancePC := by
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect22 (d : Relocation) (s : State) :
    retire d 22 s = s.setPC (s.readReg64 .lr) := by
  rfl


theorem Entry.packAlign (e : Entry b d r s) : (buffers b d r s).pack.toNat % 16 = 0 := by
  change (s.sp-64).toNat % 16 = 0
  have := e.available
  have := e.aligned
  rw [BitVec.toNat_sub,show (64 : Word).toNat = 64 from rfl]
  omega

theorem epilogue (e : Entry b d r s) (code : loaded b d t.mem)
    (live : t.status = .Running) (pc : t.pc = b+76)
    (stack : t.sp = (buffers b d r s).pack) (preserve : kept s t)
    (sel : t.readReg64 .x1 = (buffers b d r s).slot)
    (out : t.readReg64 .x4 = index (buffers b d r s) s.mem)
    (permitted : t.mem.canWrite (buffers b d r s).slot 8 = true)
    (fp : t.mem.read64 ((buffers b d r s).pack+48) = s.readReg64 .x29)
    (lr : t.mem.read64 ((buffers b d r s).pack+56) = s.readReg64 .lr)
    (rp : t.mem.canRead ((buffers b d r s).pack+48) 8 = true)
    (rl : t.mem.canRead ((buffers b d r s).pack+56) 8 = true) :
    ∃ z, Segment b d (buffers b d r s) 19 t 23 z ∧
      z.mem = t.mem.write64 (buffers b d r s).slot (index (buffers b d r s) s.mem) ∧
      z.sp = s.sp ∧ z.pc = s.readReg64 .lr ∧ z.status = .Running ∧
      z.readReg64 .x0 = t.readReg64 .x0 ∧ nonvolatile z = nonvolatile s ∧
      returnStable z = returnStable s := by
  let q := buffers b d r s
  let w := retire d 19 t
  have fw : Fetched b d q 19 t := fetch_step 19 (by decide) pc live code (by
    change [DataAccess.mk true (t.readReg64 .x1 + 0#64) 8] = _
    rw [sel,BitVec.add_zero];rfl)
  have we : w = (t.setMem (t.mem.write64 q.slot (index q s.mem))).advancePC := by
    unfold w
    rw [effect19 _ _ (by rw [sel];exact permitted),sel,out]
  have wm : w.mem = t.mem.write64 q.slot (index q s.mem) := by rw [we];rfl
  have wl : w.status = .Running := by rw [we]; exact live
  have wp : w.pc = b+80 := by rw [we,pc_advance,pc_set_mem,pc,BitVec.add_assoc];rfl
  have wc := preserveText b d _ w.mem code (by rw [wm];exact e.valid.afterText _ _)
  have ws : w.sp = q.pack := by rw [we]; exact stack
  have wk : kept s w := by rw [we];exact preserve
  have r0 : w.mem.canRead (q.pack+48) 8 = true := by
    rw [wm];exact (e.valid.afterRead _ _ 48 (by decide : 48+8 ≤ 64)).trans rp
  have r1 : w.mem.canRead (q.pack+56) 8 = true := by
    rw [wm];exact (e.valid.afterRead _ _ 56 (by decide : 56+8 ≤ 64)).trans rl
  have a0 : w.mem.read64 (q.pack+48) = s.readReg64 .x29 := by
    rw [wm];exact (e.valid.afterWord _ _ 48 (by decide : 48+8 ≤ 64)).trans fp
  have a1 : w.mem.read64 (q.pack+56) = s.readReg64 .lr := by
    rw [wm];exact (e.valid.afterWord _ _ 56 (by decide : 56+8 ≤ 64)).trans lr
  let a := retire d 20 w
  let y := retire d 21 a
  have f := fetch_step (q := q) 20 (by decide) wp wl wc (by rfl)
  have aEq : a = (w.writeReg64 .sp (w.sp+48)).advancePC := effect20 d w
  have ap : a.pc = b+84 := by rw [aEq,pc_advance,pc_write_sp,wp,BitVec.add_assoc]; rfl
  have asp : a.sp = (buffers b d r s).pack+48 := by rw [aEq,sp_advance,sp_write_sp,ws]
  have am : a.mem = w.mem := by rw [aEq,mem_advance,mem_write_sp]
  have al : a.status = .Running := by rw [aEq];exact wl
  have ac : loaded b d a.mem := by rw [am];exact wc
  have ak : kept s a := by simpa [kept,aEq] using wk
  have fa := fetch_step (q := q) 21 (by decide) ap al ac (by
    change pair false a.sp = _
    rw [asp]; rfl)
  have align : a.spAligned = true := by
    apply (RandomBlock.ARM64.sp_alignment _).mpr
    rw [asp,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (show 16 ∣ 2^64 by decide)]
    have := e.packAlign
    rw [show (48 : Word).toNat = 48 by rfl]
    omega
  have sp : a.sp + 16#64 = s.sp := by
    rw [asp,BitVec.add_assoc]
    exact BitVec.sub_add_cancel _ _
  have link : a.sp + 8#64 = (buffers b d r s).pack + 56 := by rw [asp,BitVec.add_assoc]; rfl
  have slots0 : a.mem.read64 a.sp = s.readReg64 .x29 := by rw [am,asp]; exact a0
  have slots1 : a.mem.read64 (a.sp+8#64) = s.readReg64 .lr := by rw [am,link]; exact a1
  have yEq : y = (((a.writeReg64 .sp s.sp).writeReg64 .x29
      (s.readReg64 .x29)).writeReg64 .lr (s.readReg64 .lr)).advancePC := by
    unfold y
    rw [effect21 _ _ align (by rw [am,asp]; exact r0) (by rw [am,link]; exact r1),
      sp,slots0,slots1]
  have yp : y.pc = b+88 := by
    rw [yEq,pc_advance]
    change a.pc + _ = _
    rw [ap,BitVec.add_assoc]; rfl
  have ym : y.mem = w.mem := by rw [yEq]; exact am
  have yl : y.status = .Running := by rw [yEq]; exact al
  have yc : loaded b d y.mem := by rw [ym];exact wc
  have fy := fetch_step (q := q) 22 (by decide) yp yl yc (by rfl)
  have ynv : nonvolatile y = nonvolatile s := by rw [yEq]; exact RandomBlock.ARM64.restoreNV _ _ _ ak
  have yr : returnStable y = returnStable s := by simpa [yEq,Reg.x29,Reg.lr] using ak.1
  refine ⟨retire d 22 y,.snoc (.snoc (.snoc (.snoc .start fw) f) fa) fy,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [effect22]
  · exact ym.trans wm
  · rw [yEq]; rfl
  · exact congrFun ynv 12
  · exact yl
  · rw [yEq,aEq,we];rfl
  · exact ynv
  · exact (retStable_pc _ _).trans yr



end Libp2p.RandomBelow.ARM64
