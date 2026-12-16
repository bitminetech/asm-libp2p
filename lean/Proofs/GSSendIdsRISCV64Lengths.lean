import Proofs.GSSendIdsRISCV64Start
noncomputable section
namespace Libp2p.GSSendIds.RISCV64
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
variable {d : Word}

theorem outerTick (e : Boundary c p s) {x acc : Word} {m : Machine}
    (h : Counting d c p s t 9 x acc m) :
    ∃ u, Segment c.base c.caller t (outerRound c) u ∧
      Counting d c p s u (if x >>> 7 ≠ 0 then 9 else 12) (x >>> 7) (acc+1) m := by
  let m9 := t
  obtain ⟨l9,state,arg,sp,xreg,areg,mem⟩ := h
  have add9 := Observed.RISCV64.execute_addi (prepared c.base 9 m9) _
    (.Regidx 13) (.Regidx 13) (1) (acc) (reg13 _ _ ((prepare_read (by decide)).trans areg)) (put13 _ _)
  let m10 := advanceRegister c.base 9 m9 .x13 (acc+1)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x13 (acc+1) rfl (by decide) rfl add9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have v10 : m10.regs.get? .x12 = some (x) := by
    simp (disch := decide) only [m10,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m9,state,arg,sp,xreg,areg]
  have ex10 := execute_srli (prepared c.base 10 m10) _ (.Regidx 12) (.Regidx 12) (x)
    (reg12 _ _ ((prepare_read (by decide)).trans v10)) (put12 _ _)
  let m11 := advanceRegister c.base 10 m10 .x12 (x >>> 7)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x12 (x >>> 7) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have v11 : m11.regs.get? .x12 = some (x >>> 7) := advance_known _ _ _ _ _ (by decide)
  let m12 := go c.base 11 9 m11 (x >>> 7 ≠ 0)
  obtain ⟨h11,l12⟩ := l11.choose (j:=9) (k:=12) e rfl (x >>> 7 ≠ 0)
    (branch11 e l11 v11)
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  refine ⟨m12,r9 ( r10 ( r11 ( .done _))),⟨l12,?_, ?_, ?_, ?_, ?_, (go_mem _ _ _ _ _).trans mem⟩⟩
  all_goals simp (disch := decide) only [m12,m11,m10,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m9,state,arg,sp,xreg,areg]

theorem outerLoop (e : Boundary c p s) {x acc : Word} {m : Machine} {xs : List Byte}
    (enc : GSRpc.Encoding x xs) (h : Counting d c p s t 9 x acc m) :
    ∃ u, Segment c.base c.caller t (steps (outerRound c) (outerRound c) xs.length) u ∧
      Counting d c p s u 12 0 (acc+word xs.length) m := by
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

end Libp2p.GSSendIds.RISCV64
