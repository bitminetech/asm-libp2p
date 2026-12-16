import Proofs.GSSendPartialRISCV64Held
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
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

variable {d : Word} {c : Call} {p : Mapping} {s t u : Machine}


open GSRpc (writes emit)
open MsPut.RISCV64 (writeByte byte_congr)

theorem outerLastRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing d c p s t 33 a w m) (fit : c.payload a) (size : w < 128) :
    ∃ u, Segment c.base c.caller t (outerLast c a) u ∧
      Writing d c p s u 41 (a+1) w (writeByte p m a (w.truncate 8)) := by
  let m33 := t
  obtain ⟨l33,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch33 e l33 value limit
  dsimp only at ex
  rw [if_pos size] at ex
  let m39 := redirect c.base 33 39 m33
  obtain ⟨h33,l39⟩ := l33.taken (j:=39) e ex
  have r33 : Recorded c (event c.base 33) m33 m39 := h33.recorded rfl
  have ptr39 : m39.regs.get? .x12 = some a := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m39,m33,sp,arg,xreg,state,value,limit]
  have src39 : m39.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m39,m33,sp,arg,xreg,state,value,limit]
  let m40 := stored c p 39 m39 a ((w).truncate 8)
  obtain ⟨h39,l40⟩ := byteWrite e (j:=40) (v:=w) l39 fit ptr39 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src39)) rfl rfl nz
  have r39 : Recorded c (event c.base 39 (some (a,1))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr39]; simp
  have v40 : m40.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m40,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m39,m33,sp,arg,xreg,state,value,limit]
  have add40 := Observed.RISCV64.execute_addi (prepared c.base 40 m40) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v40)) (put12 _ _)
  let m41 := advanceRegister c.base 40 m40 .x12 (a+1)
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x12 (a+1) rfl (by decide) rfl add40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  refine ⟨m41,r33 (r39 ( r40 ( .done _))),⟨l41,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=w.truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m41,m40,m39,m33,sp,arg,xreg,state,value,limit,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known]

theorem outerMoreRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing d c p s t 33 a w m) (fit : c.payload a) (size : ¬w < 128) :
    ∃ u, Segment c.base c.caller t (outerMore c a) u ∧
      Writing d c p s u 33 (a+1) (w >>> 7) (writeByte p m a ((w ||| 128).truncate 8)) := by
  let m33 := t
  obtain ⟨l33,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch33 e l33 value limit
  dsimp only at ex
  rw [if_neg size] at ex
  let m34 := proceed c.base 33 m33
  obtain ⟨h33,l34⟩ := l33.fall (j:=34) e rfl ex
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have val : m34.regs.get? .x14 = some w := (proceeded _ _ _ _ (by decide) (by decide)).trans value
  have ori := execute_ori (prepared c.base 34 m34) _ (.Regidx 14) (.Regidx 15) 128 w
    (reg14 _ _ ((prepare_read (by decide)).trans val)) (put15 _ _)
  let m35 := advanceRegister c.base 34 m34 .x15 (w ||| 128)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x15 (w ||| 128) rfl (by decide) rfl ori
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have ptr35 : m35.regs.get? .x12 = some a := by
    simp (disch := decide) only [m35,m34,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m33,sp,arg,xreg,state,value,limit]
  have src35 : m35.regs.get? .x15 = some ((w ||| 128)) := by
    simp (disch := decide) only [m35,m34,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m33,sp,arg,xreg,state,value,limit]
  let m36 := stored c p 35 m35 a (((w ||| 128)).truncate 8)
  obtain ⟨h35,l36⟩ := byteWrite e (j:=36) (v:=(w ||| 128)) l35 fit ptr35 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans src35)) rfl rfl nz
  have r35 : Recorded c (event c.base 35 (some (a,1))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr35]; simp
  have v36 : m36.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m36,m35,m34,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m33,sp,arg,xreg,state,value,limit]
  have add36 := Observed.RISCV64.execute_addi (prepared c.base 36 m36) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v36)) (put12 _ _)
  let m37 := advanceRegister c.base 36 m36 .x12 (a+1)
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x12 (a+1) rfl (by decide) rfl add36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have v37 : m37.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [m37,m36,m35,m34,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m33,sp,arg,xreg,state,value,limit]
  have ex37 := execute_srli (prepared c.base 37 m37) _ (.Regidx 14) (.Regidx 14) (w)
    (reg14 _ _ ((prepare_read (by decide)).trans v37)) (put14 _ _)
  let m38 := advanceRegister c.base 37 m37 .x14 (w >>> 7)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x14 (w >>> 7) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  let m39 := redirect c.base 38 33 m38
  obtain ⟨h38,l39⟩ := l38.taken (j:=33) e (branch38 e l38)
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  refine ⟨m39,r33 ( r34 ( r35 ( r36 ( r37 ( r38 ( .done _)))))),⟨l39,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=(w ||| 128).truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m39,m38,m37,m36,m35,m34,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m33,sp,arg,xreg,state,value,limit]

end Libp2p.GSSendPartial.RISCV64
