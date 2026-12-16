import Proofs.GSSendGraftRISCV64Start
noncomputable section
namespace Libp2p.GSSendGraft.RISCV64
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

theorem outerTick (e : Boundary c p s) {x acc : Word} {m : Machine}
    (h : Counting c p s t 14 x acc m) :
    ∃ u, Segment c.base c.caller t (outerRound c) u ∧
      Counting c p s u (if x >>> 7 ≠ 0 then 14 else 17) (x >>> 7) (acc+1) m := by
  let m14 := t
  obtain ⟨l14,state,arg,sp,xreg,areg,mem⟩ := h
  have add14 := Observed.RISCV64.execute_addi (prepared c.base 14 m14) _
    (.Regidx 13) (.Regidx 13) (1) (acc) (reg13 _ _ ((prepare_read (by decide)).trans areg)) (put13 _ _)
  let m15 := advanceRegister c.base 14 m14 .x13 (acc+1)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x13 (acc+1) rfl (by decide) rfl add14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have v15 : m15.regs.get? .x12 = some (x) := by
    simp (disch := decide) only [m15,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m14,state,arg,sp,xreg,areg]
  have ex15 := execute_srli (prepared c.base 15 m15) _ (.Regidx 12) (.Regidx 12) (x)
    (reg12 _ _ ((prepare_read (by decide)).trans v15)) (put12 _ _)
  let m16 := advanceRegister c.base 15 m15 .x12 (x >>> 7)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x12 (x >>> 7) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have v16 : m16.regs.get? .x12 = some (x >>> 7) := advance_known _ _ _ _ _ (by decide)
  let m17 := go c.base 16 14 m16 (x >>> 7 ≠ 0)
  obtain ⟨h16,l17⟩ := l16.choose (j:=14) (k:=17) e rfl (x >>> 7 ≠ 0)
    (branch16 e l16 v16)
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  refine ⟨m17,r14 ( r15 ( r16 ( .done _))),⟨l17,?_, ?_, ?_, ?_, ?_, (go_mem _ _ _ _ _).trans mem⟩⟩
  all_goals simp (disch := decide) only [m17,m16,m15,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m14,state,arg,sp,xreg,areg]

theorem outerLoop (e : Boundary c p s) {x acc : Word} {m : Machine} {xs : List Byte}
    (enc : GSRpc.Encoding x xs) (h : Counting c p s t 14 x acc m) :
    ∃ u, Segment c.base c.caller t (steps (outerRound c) (outerRound c) xs.length) u ∧
      Counting c p s u 17 0 (acc+word xs.length) m := by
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

end Libp2p.GSSendGraft.RISCV64
