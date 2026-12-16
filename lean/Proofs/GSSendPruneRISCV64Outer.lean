import Proofs.GSSendPruneRISCV64Held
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


open GSRpc (writes emit)
open MsPut.RISCV64 (writeByte byte_congr)

theorem outerLastRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 36 a w m) (fit : c.payload a) (size : w < 128) :
    ∃ u, Segment c.base c.caller t (outerLast c a) u ∧
      Writing c p s u 44 (a+1) w (writeByte p m a (w.truncate 8)) := by
  let m36 := t
  obtain ⟨l36,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch36 e l36 value limit
  dsimp only at ex
  rw [if_pos size] at ex
  let m42 := redirect c.base 36 42 m36
  obtain ⟨h36,l42⟩ := l36.taken (j:=42) e ex
  have r36 : Recorded c (event c.base 36) m36 m42 := h36.recorded rfl
  have ptr42 : m42.regs.get? .x12 = some a := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m42,m36,sp,arg,xreg,state,value,limit]
  have src42 : m42.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m42,m36,sp,arg,xreg,state,value,limit]
  let m43 := stored c p 42 m42 a ((w).truncate 8)
  obtain ⟨h42,l43⟩ := byteWrite e (j:=43) (v:=w) l42 fit ptr42 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src42)) rfl rfl nz
  have r42 : Recorded c (event c.base 42 (some (a,1))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr42]; simp
  have v43 : m43.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m43,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m42,m36,sp,arg,xreg,state,value,limit]
  have add43 := Observed.RISCV64.execute_addi (prepared c.base 43 m43) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v43)) (put12 _ _)
  let m44 := advanceRegister c.base 43 m43 .x12 (a+1)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x12 (a+1) rfl (by decide) rfl add43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  refine ⟨m44,r36 (r42 ( r43 ( .done _))),⟨l44,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=w.truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m44,m43,m42,m36,sp,arg,xreg,state,value,limit,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known]

theorem outerMoreRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 36 a w m) (fit : c.payload a) (size : ¬w < 128) :
    ∃ u, Segment c.base c.caller t (outerMore c a) u ∧
      Writing c p s u 36 (a+1) (w >>> 7) (writeByte p m a ((w ||| 128).truncate 8)) := by
  let m36 := t
  obtain ⟨l36,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch36 e l36 value limit
  dsimp only at ex
  rw [if_neg size] at ex
  let m37 := proceed c.base 36 m36
  obtain ⟨h36,l37⟩ := l36.fall (j:=37) e rfl ex
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have val : m37.regs.get? .x14 = some w := (proceeded _ _ _ _ (by decide) (by decide)).trans value
  have ori := execute_ori (prepared c.base 37 m37) _ (.Regidx 14) (.Regidx 15) 128 w
    (reg14 _ _ ((prepare_read (by decide)).trans val)) (put15 _ _)
  let m38 := advanceRegister c.base 37 m37 .x15 (w ||| 128)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x15 (w ||| 128) rfl (by decide) rfl ori
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have ptr38 : m38.regs.get? .x12 = some a := by
    simp (disch := decide) only [m38,m37,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m36,sp,arg,xreg,state,value,limit]
  have src38 : m38.regs.get? .x15 = some ((w ||| 128)) := by
    simp (disch := decide) only [m38,m37,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m36,sp,arg,xreg,state,value,limit]
  let m39 := stored c p 38 m38 a (((w ||| 128)).truncate 8)
  obtain ⟨h38,l39⟩ := byteWrite e (j:=39) (v:=(w ||| 128)) l38 fit ptr38 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans src38)) rfl rfl nz
  have r38 : Recorded c (event c.base 38 (some (a,1))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr38]; simp
  have v39 : m39.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m39,m38,m37,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m36,sp,arg,xreg,state,value,limit]
  have add39 := Observed.RISCV64.execute_addi (prepared c.base 39 m39) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v39)) (put12 _ _)
  let m40 := advanceRegister c.base 39 m39 .x12 (a+1)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x12 (a+1) rfl (by decide) rfl add39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have v40 : m40.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [m40,m39,m38,m37,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m36,sp,arg,xreg,state,value,limit]
  have ex40 := execute_srli (prepared c.base 40 m40) _ (.Regidx 14) (.Regidx 14) (w)
    (reg14 _ _ ((prepare_read (by decide)).trans v40)) (put14 _ _)
  let m41 := advanceRegister c.base 40 m40 .x14 (w >>> 7)
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x14 (w >>> 7) rfl (by decide) rfl ex40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  let m42 := redirect c.base 41 36 m41
  obtain ⟨h41,l42⟩ := l41.taken (j:=36) e (branch41 e l41)
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  refine ⟨m42,r36 ( r37 ( r38 ( r39 ( r40 ( r41 ( .done _)))))),⟨l42,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=(w ||| 128).truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m42,m41,m40,m39,m38,m37,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m36,sp,arg,xreg,state,value,limit]

end Libp2p.GSSendPrune.RISCV64
