import Models.RpcMsgRISCV64Events
import Proofs.RpcMsgRISCV64Byte
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem stageOne (e : Boundary c p s) (h : At c p s t (c.base+332)) (val : Byte)
    (src : t.regs.get? .x14 = some (x)) (dst : t.regs.get? .x15 = some (y)) (len : t.regs.get? .x16 = some (v))
    (rd : c.stackBytes x ∨ c.a.data x) (wr : c.owned y) (away : ¬protectedByte c y)
    (data : (view p t).read8 x = val) :
    ∃ u, Segment c.base c.caller t (stageOneEvents c x y) u ∧ At c p s u (c.base+340) ∧
      (view p u) = (view p t).write8 y val ∧
      u.regs.get? .x14 = some (x) ∧ u.regs.get? .x15 = some (y) ∧ u.regs.get? .x16 = some (v) := by
  have live : Live c p s t 83 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let a := advanceRegister c.base 83 t .x17 (val.setWidth 64)
  obtain ⟨r,la⟩ := live.loadByte (j:=84) (a:=x) (ptr:=x) (x:=val) e 0 rfl rd
    (BitVec.add_zero x) src data rfl
  let u := advanceByte p c.base 84 a y val
  have d : a.regs.get? .x15 = some y := by simp (disch := decide) only [a,advance_other,dst]
  have xval : a.regs.get? .x17 = some (val.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  obtain ⟨w,lu,frame,mem⟩ := la.storeByte (j:=85) e wr val d xval rfl rfl
    (Same.advance h.frame c.base 83 .x17 (val.setWidth 64))
  have rr : Recorded c (event c.base 83 (some (x,1))) t a := by
    apply r.recorded
    change event c.base 83 ((t.regs.get? .x14).map fun p => (p+0#64,1)) = _
    rw [src]; simp
  have ww : Recorded c (event c.base 84 (some (y,1))) a u := by
    apply w.recorded
    change event c.base 84 ((a.regs.get? .x15).map fun p => (p+0#64,1)) = _
    rw [d]; simp
  have saved : Slots c s (view p u) := by
    rw [show view p u = (view p t).write8 y val from mem]
    exact h.saved.byteAt y val away
  refine ⟨u,rr (ww (.done _)),⟨⟨lu.stable,frame,saved⟩,lu.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [u,a,byte_other,advance_other,h.stack,src,dst,len]


theorem copyDataOne (e : Boundary c p s) (h : At c p s t (c.base+736)) (val : Byte)
    (src : t.regs.get? .x14 = some (x)) (dst : t.regs.get? .x15 = some (y)) (len : t.regs.get? .x16 = some (v))
    (rd : c.stackBytes x ∨ c.a.data x) (wr : c.owned y) (away : ¬protectedByte c y)
    (data : (view p t).read8 x = val) :
    ∃ u, Segment c.base c.caller t (copyDataOneEvents c x y) u ∧ At c p s u (c.base+744) ∧
      (view p u) = (view p t).write8 y val ∧
      u.regs.get? .x14 = some (x) ∧ u.regs.get? .x15 = some (y) ∧ u.regs.get? .x16 = some (v) := by
  have live : Live c p s t 184 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let a := advanceRegister c.base 184 t .x17 (val.setWidth 64)
  obtain ⟨r,la⟩ := live.loadByte (j:=185) (a:=x) (ptr:=x) (x:=val) e 0 rfl rd
    (BitVec.add_zero x) src data rfl
  let u := advanceByte p c.base 185 a y val
  have d : a.regs.get? .x15 = some y := by simp (disch := decide) only [a,advance_other,dst]
  have xval : a.regs.get? .x17 = some (val.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  obtain ⟨w,lu,frame,mem⟩ := la.storeByte (j:=186) e wr val d xval rfl rfl
    (Same.advance h.frame c.base 184 .x17 (val.setWidth 64))
  have rr : Recorded c (event c.base 184 (some (x,1))) t a := by
    apply r.recorded
    change event c.base 184 ((t.regs.get? .x14).map fun p => (p+0#64,1)) = _
    rw [src]; simp
  have ww : Recorded c (event c.base 185 (some (y,1))) a u := by
    apply w.recorded
    change event c.base 185 ((a.regs.get? .x15).map fun p => (p+0#64,1)) = _
    rw [d]; simp
  have saved : Slots c s (view p u) := by
    rw [show view p u = (view p t).write8 y val from mem]
    exact h.saved.byteAt y val away
  refine ⟨u,rr (ww (.done _)),⟨⟨lu.stable,frame,saved⟩,lu.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [u,a,byte_other,advance_other,h.stack,src,dst,len]


theorem publishOne (e : Boundary c p s) (h : At c p s t (c.base+968)) (val : Byte)
    (src : t.regs.get? .x14 = some (x)) (dst : t.regs.get? .x15 = some (y)) (len : t.regs.get? .x16 = some (v))
    (rd : c.stackBytes x ∨ c.a.data x) (wr : c.owned y) (away : ¬protectedByte c y)
    (data : (view p t).read8 x = val) :
    ∃ u, Segment c.base c.caller t (publishOneEvents c x y) u ∧ At c p s u (c.base+976) ∧
      (view p u) = (view p t).write8 y val ∧
      u.regs.get? .x14 = some (x) ∧ u.regs.get? .x15 = some (y) ∧ u.regs.get? .x16 = some (v) := by
  have live : Live c p s t 242 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let a := advanceRegister c.base 242 t .x17 (val.setWidth 64)
  obtain ⟨r,la⟩ := live.loadByte (j:=243) (a:=x) (ptr:=x) (x:=val) e 0 rfl rd
    (BitVec.add_zero x) src data rfl
  let u := advanceByte p c.base 243 a y val
  have d : a.regs.get? .x15 = some y := by simp (disch := decide) only [a,advance_other,dst]
  have xval : a.regs.get? .x17 = some (val.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  obtain ⟨w,lu,frame,mem⟩ := la.storeByte (j:=244) e wr val d xval rfl rfl
    (Same.advance h.frame c.base 242 .x17 (val.setWidth 64))
  have rr : Recorded c (event c.base 242 (some (x,1))) t a := by
    apply r.recorded
    change event c.base 242 ((t.regs.get? .x14).map fun p => (p+0#64,1)) = _
    rw [src]; simp
  have ww : Recorded c (event c.base 243 (some (y,1))) a u := by
    apply w.recorded
    change event c.base 243 ((a.regs.get? .x15).map fun p => (p+0#64,1)) = _
    rw [d]; simp
  have saved : Slots c s (view p u) := by
    rw [show view p u = (view p t).write8 y val from mem]
    exact h.saved.byteAt y val away
  refine ⟨u,rr (ww (.done _)),⟨⟨lu.stable,frame,saved⟩,lu.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [u,a,byte_other,advance_other,h.stack,src,dst,len]


end Libp2p.RpcMsg.RISCV64
