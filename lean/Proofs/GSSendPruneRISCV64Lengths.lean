import Proofs.GSSendPruneRISCV64Start
noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open GSRpc (steps zeroShift)
theorem innerTick (e : Boundary c p s) {x acc : Word} {m : Machine}
    (h : Counting c p s t 8 x acc m) :
    ∃ u, Segment c.base c.caller t (innerRound c) u ∧
      Counting c p s u (if x >>> 7 ≠ 0 then 8 else 11) (x >>> 7) (acc+1) m := by
  let m8 := t
  obtain ⟨l8,state,arg,sp,xreg,areg,mem⟩ := h
  have add8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _
    (.Regidx 13) (.Regidx 13) (1) (acc) (reg13 _ _ ((prepare_read (by decide)).trans areg)) (put13 _ _)
  let m9 := advanceRegister c.base 8 m8 .x13 (acc+1)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x13 (acc+1) rfl (by decide) rfl add8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have v9 : m9.regs.get? .x12 = some (x) := by
    simp (disch := decide) only [m9,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m8,state,arg,sp,xreg,areg]
  have ex9 := execute_srli (prepared c.base 9 m9) _ (.Regidx 12) (.Regidx 12) (x)
    (reg12 _ _ ((prepare_read (by decide)).trans v9)) (put12 _ _)
  let m10 := advanceRegister c.base 9 m9 .x12 (x >>> 7)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x12 (x >>> 7) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have v10 : m10.regs.get? .x12 = some (x >>> 7) := advance_known _ _ _ _ _ (by decide)
  let m11 := go c.base 10 8 m10 (x >>> 7 ≠ 0)
  obtain ⟨h10,l11⟩ := l10.choose (j:=8) (k:=11) e rfl (x >>> 7 ≠ 0)
    (branch10 e l10 v10)
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  refine ⟨m11,r8 ( r9 ( r10 ( .done _))),⟨l11,?_, ?_, ?_, ?_, ?_, (go_mem _ _ _ _ _).trans mem⟩⟩
  all_goals simp (disch := decide) only [m11,m10,m9,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m8,state,arg,sp,xreg,areg]

theorem innerLoop (e : Boundary c p s) {x acc : Word} {m : Machine} {xs : List Byte}
    (enc : GSRpc.Encoding x xs) (h : Counting c p s t 8 x acc m) :
    ∃ u, Segment c.base c.caller t (steps (innerRound c) (innerRound c) xs.length) u ∧
      Counting c p s u 11 0 (acc+word xs.length) m := by
  induction enc generalizing t acc with
  | last w small =>
    obtain ⟨u,path,g⟩ := innerTick e h
    have z := (zeroShift w).mpr small
    rw [if_neg (fun h => h z),z] at g
    exact ⟨u,path,g⟩
  | more w large enc ih =>
    obtain ⟨u,path,g⟩ := innerTick e h
    rw [if_pos (mt (zeroShift w).mp large)] at g
    obtain ⟨v,endPath,hv⟩ := ih g
    rename_i tail
    refine ⟨v,?_,?_⟩
    · have ne := enc.ne
      cases tail with
      | nil => contradiction
      | cons => exact path.append endPath
    · rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact hv

theorem backoffTick (e : Boundary c p s) {x acc : Word} {m : Machine}
    (h : Counting c p s t 13 x acc m) :
    ∃ u, Segment c.base c.caller t (backoffRound c) u ∧
      Counting c p s u (if x >>> 7 ≠ 0 then 13 else 16) (x >>> 7) (acc+1) m := by
  let m13 := t
  obtain ⟨l13,state,arg,sp,xreg,areg,mem⟩ := h
  have add13 := Observed.RISCV64.execute_addi (prepared c.base 13 m13) _
    (.Regidx 13) (.Regidx 13) (1) (acc) (reg13 _ _ ((prepare_read (by decide)).trans areg)) (put13 _ _)
  let m14 := advanceRegister c.base 13 m13 .x13 (acc+1)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x13 (acc+1) rfl (by decide) rfl add13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have v14 : m14.regs.get? .x12 = some (x) := by
    simp (disch := decide) only [m14,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m13,state,arg,sp,xreg,areg]
  have ex14 := execute_srli (prepared c.base 14 m14) _ (.Regidx 12) (.Regidx 12) (x)
    (reg12 _ _ ((prepare_read (by decide)).trans v14)) (put12 _ _)
  let m15 := advanceRegister c.base 14 m14 .x12 (x >>> 7)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x12 (x >>> 7) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have v15 : m15.regs.get? .x12 = some (x >>> 7) := advance_known _ _ _ _ _ (by decide)
  let m16 := go c.base 15 13 m15 (x >>> 7 ≠ 0)
  obtain ⟨h15,l16⟩ := l15.choose (j:=13) (k:=16) e rfl (x >>> 7 ≠ 0)
    (branch15 e l15 v15)
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  refine ⟨m16,r13 ( r14 ( r15 ( .done _))),⟨l16,?_, ?_, ?_, ?_, ?_, (go_mem _ _ _ _ _).trans mem⟩⟩
  all_goals simp (disch := decide) only [m16,m15,m14,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m13,state,arg,sp,xreg,areg]

theorem backoffLoop (e : Boundary c p s) {x acc : Word} {m : Machine} {xs : List Byte}
    (enc : GSRpc.Encoding x xs) (h : Counting c p s t 13 x acc m) :
    ∃ u, Segment c.base c.caller t (steps (backoffRound c) (backoffRound c) xs.length) u ∧
      Counting c p s u 16 0 (acc+word xs.length) m := by
  induction enc generalizing t acc with
  | last w small =>
    obtain ⟨u,path,g⟩ := backoffTick e h
    have z := (zeroShift w).mpr small
    rw [if_neg (fun h => h z),z] at g
    exact ⟨u,path,g⟩
  | more w large enc ih =>
    obtain ⟨u,path,g⟩ := backoffTick e h
    rw [if_pos (mt (zeroShift w).mp large)] at g
    obtain ⟨v,endPath,hv⟩ := ih g
    rename_i tail
    refine ⟨v,?_,?_⟩
    · have ne := enc.ne
      cases tail with
      | nil => contradiction
      | cons => exact path.append endPath
    · rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact hv

theorem outerTick (e : Boundary c p s) {x acc : Word} {m : Machine}
    (h : Counting c p s t 19 x acc m) :
    ∃ u, Segment c.base c.caller t (outerRound c) u ∧
      Counting c p s u (if x >>> 7 ≠ 0 then 19 else 22) (x >>> 7) (acc+1) m := by
  let m19 := t
  obtain ⟨l19,state,arg,sp,xreg,areg,mem⟩ := h
  have add19 := Observed.RISCV64.execute_addi (prepared c.base 19 m19) _
    (.Regidx 13) (.Regidx 13) (1) (acc) (reg13 _ _ ((prepare_read (by decide)).trans areg)) (put13 _ _)
  let m20 := advanceRegister c.base 19 m19 .x13 (acc+1)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x13 (acc+1) rfl (by decide) rfl add19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have v20 : m20.regs.get? .x12 = some (x) := by
    simp (disch := decide) only [m20,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m19,state,arg,sp,xreg,areg]
  have ex20 := execute_srli (prepared c.base 20 m20) _ (.Regidx 12) (.Regidx 12) (x)
    (reg12 _ _ ((prepare_read (by decide)).trans v20)) (put12 _ _)
  let m21 := advanceRegister c.base 20 m20 .x12 (x >>> 7)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x12 (x >>> 7) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have v21 : m21.regs.get? .x12 = some (x >>> 7) := advance_known _ _ _ _ _ (by decide)
  let m22 := go c.base 21 19 m21 (x >>> 7 ≠ 0)
  obtain ⟨h21,l22⟩ := l21.choose (j:=19) (k:=22) e rfl (x >>> 7 ≠ 0)
    (branch21 e l21 v21)
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  refine ⟨m22,r19 ( r20 ( r21 ( .done _))),⟨l22,?_, ?_, ?_, ?_, ?_, (go_mem _ _ _ _ _).trans mem⟩⟩
  all_goals simp (disch := decide) only [m22,m21,m20,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m19,state,arg,sp,xreg,areg]

theorem outerLoop (e : Boundary c p s) {x acc : Word} {m : Machine} {xs : List Byte}
    (enc : GSRpc.Encoding x xs) (h : Counting c p s t 19 x acc m) :
    ∃ u, Segment c.base c.caller t (steps (outerRound c) (outerRound c) xs.length) u ∧
      Counting c p s u 22 0 (acc+word xs.length) m := by
  induction enc generalizing t acc with
  | last w small =>
    obtain ⟨u,path,g⟩ := outerTick e h
    have z := (zeroShift w).mpr small
    rw [if_neg (fun h => h z),z] at g
    exact ⟨u,path,g⟩
  | more w large enc ih =>
    obtain ⟨u,path,g⟩ := outerTick e h
    rw [if_pos (mt (zeroShift w).mp large)] at g
    obtain ⟨v,endPath,hv⟩ := ih g
    rename_i tail
    refine ⟨v,?_,?_⟩
    · have ne := enc.ne
      cases tail with
      | nil => contradiction
      | cons => exact path.append endPath
    · rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact hv

end Libp2p.GSSendPrune.RISCV64
