import Proofs.GSSendIdsRISCV64Held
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

variable {d : Word} {c : Call} {p : Mapping} {s t u : Machine}


open GSRpc (writes emit)
open MsPut.RISCV64 (writeByte byte_congr)

theorem outerLastRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing d c p s t 28 a w m) (fit : c.payload a) (size : w < 128) :
    ∃ u, Segment c.base c.caller t (outerLast c a) u ∧
      Writing d c p s u 36 (a+1) w (writeByte p m a (w.truncate 8)) := by
  let m28 := t
  obtain ⟨l28,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch28 e l28 value limit
  dsimp only at ex
  rw [if_pos size] at ex
  let m34 := redirect c.base 28 34 m28
  obtain ⟨h28,l34⟩ := l28.taken (j:=34) e ex
  have r28 : Recorded c (event c.base 28) m28 m34 := h28.recorded rfl
  have ptr34 : m34.regs.get? .x12 = some a := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m34,m28,sp,arg,xreg,state,value,limit]
  have src34 : m34.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m34,m28,sp,arg,xreg,state,value,limit]
  let m35 := stored c p 34 m34 a ((w).truncate 8)
  obtain ⟨h34,l35⟩ := byteWrite e (j:=35) (v:=w) l34 fit ptr34 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src34)) rfl rfl nz
  have r34 : Recorded c (event c.base 34 (some (a,1))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr34]; simp
  have v35 : m35.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m35,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m34,m28,sp,arg,xreg,state,value,limit]
  have add35 := Observed.RISCV64.execute_addi (prepared c.base 35 m35) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v35)) (put12 _ _)
  let m36 := advanceRegister c.base 35 m35 .x12 (a+1)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x12 (a+1) rfl (by decide) rfl add35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  refine ⟨m36,r28 (r34 ( r35 ( .done _))),⟨l36,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=w.truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m36,m35,m34,m28,sp,arg,xreg,state,value,limit,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known]

theorem outerMoreRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing d c p s t 28 a w m) (fit : c.payload a) (size : ¬w < 128) :
    ∃ u, Segment c.base c.caller t (outerMore c a) u ∧
      Writing d c p s u 28 (a+1) (w >>> 7) (writeByte p m a ((w ||| 128).truncate 8)) := by
  let m28 := t
  obtain ⟨l28,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch28 e l28 value limit
  dsimp only at ex
  rw [if_neg size] at ex
  let m29 := proceed c.base 28 m28
  obtain ⟨h28,l29⟩ := l28.fall (j:=29) e rfl ex
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have val : m29.regs.get? .x14 = some w := (proceeded _ _ _ _ (by decide) (by decide)).trans value
  have ori := execute_ori (prepared c.base 29 m29) _ (.Regidx 14) (.Regidx 15) 128 w
    (reg14 _ _ ((prepare_read (by decide)).trans val)) (put15 _ _)
  let m30 := advanceRegister c.base 29 m29 .x15 (w ||| 128)
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x15 (w ||| 128) rfl (by decide) rfl ori
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have ptr30 : m30.regs.get? .x12 = some a := by
    simp (disch := decide) only [m30,m29,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m28,sp,arg,xreg,state,value,limit]
  have src30 : m30.regs.get? .x15 = some ((w ||| 128)) := by
    simp (disch := decide) only [m30,m29,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m28,sp,arg,xreg,state,value,limit]
  let m31 := stored c p 30 m30 a (((w ||| 128)).truncate 8)
  obtain ⟨h30,l31⟩ := byteWrite e (j:=31) (v:=(w ||| 128)) l30 fit ptr30 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans src30)) rfl rfl nz
  have r30 : Recorded c (event c.base 30 (some (a,1))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr30]; simp
  have v31 : m31.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m31,m30,m29,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m28,sp,arg,xreg,state,value,limit]
  have add31 := Observed.RISCV64.execute_addi (prepared c.base 31 m31) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v31)) (put12 _ _)
  let m32 := advanceRegister c.base 31 m31 .x12 (a+1)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x12 (a+1) rfl (by decide) rfl add31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have v32 : m32.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [m32,m31,m30,m29,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m28,sp,arg,xreg,state,value,limit]
  have ex32 := execute_srli (prepared c.base 32 m32) _ (.Regidx 14) (.Regidx 14) (w)
    (reg14 _ _ ((prepare_read (by decide)).trans v32)) (put14 _ _)
  let m33 := advanceRegister c.base 32 m32 .x14 (w >>> 7)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x14 (w >>> 7) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  let m34 := redirect c.base 33 28 m33
  obtain ⟨h33,l34⟩ := l33.taken (j:=28) e (branch33 e l33)
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  refine ⟨m34,r28 ( r29 ( r30 ( r31 ( r32 ( r33 ( .done _)))))),⟨l34,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=(w ||| 128).truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m34,m33,m32,m31,m30,m29,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m28,sp,arg,xreg,state,value,limit]

end Libp2p.GSSendIds.RISCV64
