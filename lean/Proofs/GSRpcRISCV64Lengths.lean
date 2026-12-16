import Proofs.GSRpcRISCV64Held
noncomputable section
namespace Libp2p.GSRpc.RISCV64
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



theorem innerTick (e : Boundary c p s) {x acc : Word} {m : Machine}
    (h : Counting c p s t 6 x acc m) :
    ∃ u, Segment c.base c.caller t (innerRound c) u ∧
      Counting c p s u (if x >>> 7 ≠ 0 then 6 else 9) (x >>> 7) (acc+1) m := by
  let m6 := t
  obtain ⟨l6,state,arg,sp,xreg,areg,mem⟩ := h
  have add6 := Observed.RISCV64.execute_addi (prepared c.base 6 m6) _
    (.Regidx 13) (.Regidx 13) (1) (acc) (reg13 _ _ ((prepare_read (by decide)).trans areg)) (put13 _ _)
  let m7 := advanceRegister c.base 6 m6 .x13 (acc+1)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x13 (acc+1) rfl (by decide) rfl add6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have v7 : m7.regs.get? .x12 = some (x) := by
    simp (disch := decide) only [m7,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m6,state,arg,sp,xreg,areg]
  have ex7 := execute_srli (prepared c.base 7 m7) _ (.Regidx 12) (.Regidx 12) (x)
    (reg12 _ _ ((prepare_read (by decide)).trans v7)) (put12 _ _)
  let m8 := advanceRegister c.base 7 m7 .x12 (x >>> 7)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x12 (x >>> 7) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have v8 : m8.regs.get? .x12 = some (x >>> 7) := advance_known _ _ _ _ _ (by decide)
  let m9 := go c.base 8 6 m8 (x >>> 7 ≠ 0)
  obtain ⟨h8,l9⟩ := l8.choose (j:=6) (k:=9) e rfl (x >>> 7 ≠ 0)
    (branch8 e l8 v8)
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  refine ⟨m9,r6 ( r7 ( r8 ( .done _))),⟨l9,?_, ?_, ?_, ?_, ?_, (go_mem _ _ _ _ _).trans mem⟩⟩
  all_goals simp (disch := decide) only [m9,m8,m7,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m6,state,arg,sp,xreg,areg]

theorem innerLoop (e : Boundary c p s) {x acc : Word} {m : Machine} {xs : List Byte}
    (enc : GSRpc.Encoding x xs) (h : Counting c p s t 6 x acc m) :
    ∃ u, Segment c.base c.caller t (steps (innerRound c) (innerRound c) xs.length) u ∧
      Counting c p s u 9 0 (acc+word xs.length) m := by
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

theorem outerTick (e : Boundary c p s) {x acc : Word} {m : Machine}
    (h : Counting c p s t 11 x acc m) :
    ∃ u, Segment c.base c.caller t (outerRound c) u ∧
      Counting c p s u (if x >>> 7 ≠ 0 then 11 else 14) (x >>> 7) (acc+1) m := by
  let m11 := t
  obtain ⟨l11,state,arg,sp,xreg,areg,mem⟩ := h
  have add11 := Observed.RISCV64.execute_addi (prepared c.base 11 m11) _
    (.Regidx 13) (.Regidx 13) (1) (acc) (reg13 _ _ ((prepare_read (by decide)).trans areg)) (put13 _ _)
  let m12 := advanceRegister c.base 11 m11 .x13 (acc+1)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x13 (acc+1) rfl (by decide) rfl add11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have v12 : m12.regs.get? .x12 = some (x) := by
    simp (disch := decide) only [m12,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m11,state,arg,sp,xreg,areg]
  have ex12 := execute_srli (prepared c.base 12 m12) _ (.Regidx 12) (.Regidx 12) (x)
    (reg12 _ _ ((prepare_read (by decide)).trans v12)) (put12 _ _)
  let m13 := advanceRegister c.base 12 m12 .x12 (x >>> 7)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x12 (x >>> 7) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have v13 : m13.regs.get? .x12 = some (x >>> 7) := advance_known _ _ _ _ _ (by decide)
  let m14 := go c.base 13 11 m13 (x >>> 7 ≠ 0)
  obtain ⟨h13,l14⟩ := l13.choose (j:=11) (k:=14) e rfl (x >>> 7 ≠ 0)
    (branch13 e l13 v13)
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  refine ⟨m14,r11 ( r12 ( r13 ( .done _))),⟨l14,?_, ?_, ?_, ?_, ?_, (go_mem _ _ _ _ _).trans mem⟩⟩
  all_goals simp (disch := decide) only [m14,m13,m12,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m11,state,arg,sp,xreg,areg]

theorem outerLoop (e : Boundary c p s) {x acc : Word} {m : Machine} {xs : List Byte}
    (enc : GSRpc.Encoding x xs) (h : Counting c p s t 11 x acc m) :
    ∃ u, Segment c.base c.caller t (steps (outerRound c) (outerRound c) xs.length) u ∧
      Counting c p s u 14 0 (acc+word xs.length) m := by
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

end Libp2p.GSRpc.RISCV64
