import Proofs.ShuffleARM64Start

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : State}

theorem finish (e : Entry b d r f s) (h : Inv b d r f s t) (pc : t.pc = b+96) :
    ∃ v, Segment b d (buffers b d r f s).fixed 24 t 28 v ∧
      v.mem = t.mem ∧ v.readReg64 .x0 = 0 ∧ RandomBelow.ARM64.ABI s v := by
  let q := buffers b d r f s
  have code := e.text (t := t) h.stable

  let w := retire d 24 t
  have fw : Fetched b d q.fixed 24 t := fetch_step 24 (by decide) pc h.live code rfl
  have we : w = (t.writeReg64 .x0 0).advancePC := effect24 d t
  have wm : w.mem = t.mem := by rw [we];rfl
  have wl : w.status = .Running := by rw [we]; exact h.live
  have wp : w.pc = b+100 := by simp [we,pc,Reg.x0,BitVec.add_assoc]
  have wc : loaded b d w.mem := by rw [wm]; exact code
  have ws : w.sp = q.sp := by rw [we]; exact h.sp
  have wk : kept s w := by
    rw [we]
    exact h.nv.trans ⟨rfl,by intro j; interval_cases j <;> rfl⟩
  have acc := h.stable.pass e.access
  have r0 : w.mem.canRead (q.sp+32) 8 = true := by rw [wm];exact acc.load e.valid 32 (by decide)
  have r1 : w.mem.canRead (q.sp+40) 8 = true := by rw [wm];exact acc.load e.valid 40 (by decide)
  have a0 : w.mem.read64 (q.sp+32) = s.readReg64 .x29 := by rw [wm];exact h.fp
  have a1 : w.mem.read64 (q.sp+40) = s.readReg64 .lr := by rw [wm];exact h.link
  let a := retire d 25 w
  let y := retire d 26 a
  have f25 := fetch_step (q := q.fixed) 25 (by decide) wp wl wc (by rfl)
  have aEq : a = (w.writeReg64 .sp (w.sp+32)).advancePC := effect25 d w
  have ap : a.pc = b+104 := by rw [aEq,pc_advance,pc_write_sp,wp,BitVec.add_assoc]; rfl
  have asp : a.sp = (buffers b d r f s).sp+32 := by rw [aEq,sp_advance,sp_write_sp,ws]
  have am : a.mem = w.mem := by rw [aEq,mem_advance,mem_write_sp]
  have al : a.status = .Running := by rw [aEq];exact wl
  have ac : loaded b d a.mem := by rw [am];exact wc
  have ak : kept s a := by simpa [kept,aEq] using wk
  have fa := fetch_step (q := q.fixed) 26 (by decide) ap al ac (by
    change pair false a.sp = _
    rw [asp]; rfl)
  have align : a.spAligned = true := by
    apply (RandomBlock.ARM64.sp_alignment _).mpr
    rw [asp,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (show 16 ∣ 2^64 by decide)]
    have := (RandomBlock.ARM64.sp_alignment w).mp (e.align ws)
    rw [ws] at this
    change (buffers b d r f s).sp.toNat % 16 = 0 at this
    rw [show (32 : Word).toNat = 32 by rfl]
    omega
  have sp : a.sp + 16#64 = s.sp := by
    rw [asp,BitVec.add_assoc]
    exact BitVec.sub_add_cancel _ _
  have link : a.sp + 8#64 = (buffers b d r f s).sp + 40 := by rw [asp,BitVec.add_assoc]; rfl
  have slots0 : a.mem.read64 a.sp = s.readReg64 .x29 := by rw [am,asp]; exact a0
  have slots1 : a.mem.read64 (a.sp+8#64) = s.readReg64 .lr := by rw [am,link]; exact a1
  have yEq : y = (((a.writeReg64 .sp s.sp).writeReg64 .x29
      (s.readReg64 .x29)).writeReg64 .lr (s.readReg64 .lr)).advancePC := by
    unfold y
    rw [effect26 _ _ align (by rw [am,asp]; exact r0) (by rw [am,link]; exact r1),
      sp,slots0,slots1]
  have yp : y.pc = b+108 := by
    rw [yEq,pc_advance]
    change a.pc + _ = _
    rw [ap,BitVec.add_assoc]; rfl
  have ym : y.mem = w.mem := by rw [yEq]; exact am
  have yl : y.status = .Running := by rw [yEq]; exact al
  have yc : loaded b d y.mem := by rw [ym];exact wc
  have fy := fetch_step (q := q.fixed) 27 (by decide) yp yl yc (by rfl)
  have ynv : nonvolatile y = nonvolatile s := by rw [yEq]; exact RandomBlock.ARM64.restoreNV _ _ _ ak
  have yr : returnStable y = returnStable s := by simpa [yEq,Reg.x29,Reg.lr] using ak.1
  refine ⟨retire d 27 y,.snoc (.snoc (.snoc (.snoc .start fw) f25) fa) fy,
    ?_,?_,ynv,(retStable_pc _ _).trans yr,?_,?_,?_⟩ <;> rw [effect27]
  · exact ym.trans wm
  · rw [yEq,aEq,we];rfl
  · rw [yEq];rfl
  · exact congrFun ynv 12
  · exact yl

end Libp2p.Shuffle.ARM64
