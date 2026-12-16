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


open MsPut.RISCV64 (writeByte byte_congr)

theorem outerLastRun (e : Boundary c p s) (nz : chunk c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 24 a w m) (fit : c.payload a) (size : w < 128) :
    ∃ u, Segment c.base c.caller t (outerLast c a) u ∧
      Writing c p s u 32 (a+1) w (writeByte p m a (w.truncate 8)) := by
  let m24 := t
  obtain ⟨l24,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch24 e l24 value limit
  dsimp only at ex
  rw [if_pos size] at ex
  let m30 := redirect c.base 24 30 m24
  obtain ⟨h24,l30⟩ := l24.taken (j:=30) e ex
  have r24 : Recorded c (event c.base 24) m24 m30 := h24.recorded rfl
  have ptr30 : m30.regs.get? .x12 = some a := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m30,m24,sp,arg,xreg,state,value,limit]
  have src30 : m30.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m30,m24,sp,arg,xreg,state,value,limit]
  let m31 := stored c p 30 m30 a ((w).truncate 8)
  obtain ⟨h30,l31⟩ := byteWrite e (j:=31) (v:=w) l30 fit ptr30 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src30)) rfl rfl nz
  have r30 : Recorded c (event c.base 30 (some (a,1))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr30]; simp
  have v31 : m31.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m31,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m30,m24,sp,arg,xreg,state,value,limit]
  have add31 := Observed.RISCV64.execute_addi (prepared c.base 31 m31) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v31)) (put12 _ _)
  let m32 := advanceRegister c.base 31 m31 .x12 (a+1)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x12 (a+1) rfl (by decide) rfl add31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  refine ⟨m32,r24 (r30 ( r31 ( .done _))),⟨l32,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=w.truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m32,m31,m30,m24,sp,arg,xreg,state,value,limit,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known]

theorem outerMoreRun (e : Boundary c p s) (nz : chunk c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 24 a w m) (fit : c.payload a) (size : ¬w < 128) :
    ∃ u, Segment c.base c.caller t (outerMore c a) u ∧
      Writing c p s u 24 (a+1) (w >>> 7) (writeByte p m a ((w ||| 128).truncate 8)) := by
  let m24 := t
  obtain ⟨l24,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch24 e l24 value limit
  dsimp only at ex
  rw [if_neg size] at ex
  let m25 := proceed c.base 24 m24
  obtain ⟨h24,l25⟩ := l24.fall (j:=25) e rfl ex
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have val : m25.regs.get? .x14 = some w := (proceeded _ _ _ _ (by decide) (by decide)).trans value
  have ori := execute_ori (prepared c.base 25 m25) _ (.Regidx 14) (.Regidx 15) 128 w
    (reg14 _ _ ((prepare_read (by decide)).trans val)) (put15 _ _)
  let m26 := advanceRegister c.base 25 m25 .x15 (w ||| 128)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x15 (w ||| 128) rfl (by decide) rfl ori
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have ptr26 : m26.regs.get? .x12 = some a := by
    simp (disch := decide) only [m26,m25,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m24,sp,arg,xreg,state,value,limit]
  have src26 : m26.regs.get? .x15 = some ((w ||| 128)) := by
    simp (disch := decide) only [m26,m25,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m24,sp,arg,xreg,state,value,limit]
  let m27 := stored c p 26 m26 a (((w ||| 128)).truncate 8)
  obtain ⟨h26,l27⟩ := byteWrite e (j:=27) (v:=(w ||| 128)) l26 fit ptr26 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans src26)) rfl rfl nz
  have r26 : Recorded c (event c.base 26 (some (a,1))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr26]; simp
  have v27 : m27.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m27,m26,m25,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m24,sp,arg,xreg,state,value,limit]
  have add27 := Observed.RISCV64.execute_addi (prepared c.base 27 m27) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v27)) (put12 _ _)
  let m28 := advanceRegister c.base 27 m27 .x12 (a+1)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x12 (a+1) rfl (by decide) rfl add27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have v28 : m28.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [m28,m27,m26,m25,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m24,sp,arg,xreg,state,value,limit]
  have ex28 := execute_srli (prepared c.base 28 m28) _ (.Regidx 14) (.Regidx 14) (w)
    (reg14 _ _ ((prepare_read (by decide)).trans v28)) (put14 _ _)
  let m29 := advanceRegister c.base 28 m28 .x14 (w >>> 7)
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x14 (w >>> 7) rfl (by decide) rfl ex28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  let m30 := redirect c.base 29 24 m29
  obtain ⟨h29,l30⟩ := l29.taken (j:=24) e (branch29 e l29)
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  refine ⟨m30,r24 ( r25 ( r26 ( r27 ( r28 ( r29 ( .done _)))))),⟨l30,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=(w ||| 128).truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m30,m29,m28,m27,m26,m25,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m24,sp,arg,xreg,state,value,limit]

end Libp2p.GSRpc.RISCV64
