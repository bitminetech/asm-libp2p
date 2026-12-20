import Models.RpcPartialRISCV64Events
import Proofs.RpcPartialRISCV64Byte
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem stageOne (e : Boundary c p s) (h : At c p s t (c.base+380)) (val : Byte)
    (src : t.regs.get? .x14 = some (x)) (dst : t.regs.get? .x15 = some (y)) (len : t.regs.get? .x16 = some (v))
    (rd : c.stackBytes x ∨ c.a.data x) (wr : c.owned y) (away : ¬covers c.frame 48 y)
    (data : (view p t).read8 x = val) :
    ∃ u, Segment c.base c.caller t (stageOneEvents c x y) u ∧ At c p s u (c.base+388) ∧
      (view p u) = (view p t).write8 y val ∧
      u.regs.get? .x14 = some (x) ∧ u.regs.get? .x15 = some (y) ∧ u.regs.get? .x16 = some (v) := by
  have live : Live c p s t 95 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let a := advanceRegister c.base 95 t .x17 (val.setWidth 64)
  obtain ⟨r,la⟩ := live.loadByte (j:=96) (a:=x) (ptr:=x) (x:=val) e 0 rfl rd
    (BitVec.add_zero x) src data rfl
  let u := advanceByte p c.base 96 a y val
  have d : a.regs.get? .x15 = some y := by simp (disch := decide) only [a,advance_other,dst]
  have xval : a.regs.get? .x17 = some (val.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  obtain ⟨w,lu,frame,mem⟩ := la.storeByte (j:=97) e wr val d xval rfl rfl
    (Same.advance h.frame c.base 95 .x17 (val.setWidth 64))
  have rr : Recorded c (event c.base 95 (some (x,1))) t a := by
    apply r.recorded
    change event c.base 95 ((t.regs.get? .x14).map fun p => (p+0#64,1)) = _
    rw [src]; simp
  have ww : Recorded c (event c.base 96 (some (y,1))) a u := by
    apply w.recorded
    change event c.base 96 ((a.regs.get? .x15).map fun p => (p+0#64,1)) = _
    rw [d]; simp
  have saved : Slots c s (view p u) := by
    rw [show view p u = (view p t).write8 y val from mem]
    exact h.saved.byteAt y val away
  refine ⟨u,rr (ww (.done _)),⟨⟨lu.stable,frame,saved⟩,lu.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [u,a,byte_other,advance_other,h.stack,src,dst,len]


theorem publishOne (e : Boundary c p s) (h : At c p s t (c.base+720)) (val : Byte)
    (src : t.regs.get? .x14 = some (x)) (dst : t.regs.get? .x15 = some (y)) (len : t.regs.get? .x16 = some (v))
    (rd : c.stackBytes x ∨ c.a.data x) (wr : c.owned y) (away : ¬covers c.frame 48 y)
    (data : (view p t).read8 x = val) :
    ∃ u, Segment c.base c.caller t (publishOneEvents c x y) u ∧ At c p s u (c.base+728) ∧
      (view p u) = (view p t).write8 y val ∧
      u.regs.get? .x14 = some (x) ∧ u.regs.get? .x15 = some (y) ∧ u.regs.get? .x16 = some (v) := by
  have live : Live c p s t 180 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  let a := advanceRegister c.base 180 t .x17 (val.setWidth 64)
  obtain ⟨r,la⟩ := live.loadByte (j:=181) (a:=x) (ptr:=x) (x:=val) e 0 rfl rd
    (BitVec.add_zero x) src data rfl
  let u := advanceByte p c.base 181 a y val
  have d : a.regs.get? .x15 = some y := by simp (disch := decide) only [a,advance_other,dst]
  have xval : a.regs.get? .x17 = some (val.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  obtain ⟨w,lu,frame,mem⟩ := la.storeByte (j:=182) e wr val d xval rfl rfl
    (Same.advance h.frame c.base 180 .x17 (val.setWidth 64))
  have rr : Recorded c (event c.base 180 (some (x,1))) t a := by
    apply r.recorded
    change event c.base 180 ((t.regs.get? .x14).map fun p => (p+0#64,1)) = _
    rw [src]; simp
  have ww : Recorded c (event c.base 181 (some (y,1))) a u := by
    apply w.recorded
    change event c.base 181 ((a.regs.get? .x15).map fun p => (p+0#64,1)) = _
    rw [d]; simp
  have saved : Slots c s (view p u) := by
    rw [show view p u = (view p t).write8 y val from mem]
    exact h.saved.byteAt y val away
  refine ⟨u,rr (ww (.done _)),⟨⟨lu.stable,frame,saved⟩,lu.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [u,a,byte_other,advance_other,h.stack,src,dst,len]


end Libp2p.RpcPartial.RISCV64
