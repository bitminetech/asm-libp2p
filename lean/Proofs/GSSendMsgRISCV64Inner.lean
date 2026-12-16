import Proofs.GSSendMsgRISCV64Held
noncomputable section
namespace Libp2p.GSSendMsg.RISCV64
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

theorem innerLastRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 56 a w m) (fit : c.payload a) (size : w < 128) :
    ∃ u, Segment c.base c.caller t (innerLast c a) u ∧
      Writing c p s u 64 (a+1) w (writeByte p m a (w.truncate 8)) := by
  let m56 := t
  obtain ⟨l56,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch56 e l56 value limit
  dsimp only at ex
  rw [if_pos size] at ex
  let m62 := redirect c.base 56 62 m56
  obtain ⟨h56,l62⟩ := l56.taken (j:=62) e ex
  have r56 : Recorded c (event c.base 56) m56 m62 := h56.recorded rfl
  have ptr62 : m62.regs.get? .x12 = some a := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m62,m56,sp,arg,xreg,state,value,limit]
  have src62 : m62.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m62,m56,sp,arg,xreg,state,value,limit]
  let m63 := stored c p 62 m62 a ((w).truncate 8)
  obtain ⟨h62,l63⟩ := byteWrite e (j:=63) (v:=w) l62 fit ptr62 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src62)) rfl rfl nz
  have r62 : Recorded c (event c.base 62 (some (a,1))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr62]; simp
  have v63 : m63.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m63,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m62,m56,sp,arg,xreg,state,value,limit]
  have add63 := Observed.RISCV64.execute_addi (prepared c.base 63 m63) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v63)) (put12 _ _)
  let m64 := advanceRegister c.base 63 m63 .x12 (a+1)
  obtain ⟨h63,l64⟩ := l63.writeReg (j:=64) e .x12 (a+1) rfl (by decide) rfl add63
  have r63 : Recorded c (event c.base 63) m63 m64 := h63.recorded rfl
  refine ⟨m64,r56 (r62 ( r63 ( .done _))),⟨l64,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=w.truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m64,m63,m62,m56,sp,arg,xreg,state,value,limit,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known]

theorem innerMoreRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 56 a w m) (fit : c.payload a) (size : ¬w < 128) :
    ∃ u, Segment c.base c.caller t (innerMore c a) u ∧
      Writing c p s u 56 (a+1) (w >>> 7) (writeByte p m a ((w ||| 128).truncate 8)) := by
  let m56 := t
  obtain ⟨l56,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch56 e l56 value limit
  dsimp only at ex
  rw [if_neg size] at ex
  let m57 := proceed c.base 56 m56
  obtain ⟨h56,l57⟩ := l56.fall (j:=57) e rfl ex
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have val : m57.regs.get? .x14 = some w := (proceeded _ _ _ _ (by decide) (by decide)).trans value
  have ori := execute_ori (prepared c.base 57 m57) _ (.Regidx 14) (.Regidx 15) 128 w
    (reg14 _ _ ((prepare_read (by decide)).trans val)) (put15 _ _)
  let m58 := advanceRegister c.base 57 m57 .x15 (w ||| 128)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x15 (w ||| 128) rfl (by decide) rfl ori
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have ptr58 : m58.regs.get? .x12 = some a := by
    simp (disch := decide) only [m58,m57,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m56,sp,arg,xreg,state,value,limit]
  have src58 : m58.regs.get? .x15 = some ((w ||| 128)) := by
    simp (disch := decide) only [m58,m57,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m56,sp,arg,xreg,state,value,limit]
  let m59 := stored c p 58 m58 a (((w ||| 128)).truncate 8)
  obtain ⟨h58,l59⟩ := byteWrite e (j:=59) (v:=(w ||| 128)) l58 fit ptr58 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans src58)) rfl rfl nz
  have r58 : Recorded c (event c.base 58 (some (a,1))) m58 m59 := by
    apply h58.recorded
    change event c.base 58 ((m58.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr58]; simp
  have v59 : m59.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m59,m58,m57,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m56,sp,arg,xreg,state,value,limit]
  have add59 := Observed.RISCV64.execute_addi (prepared c.base 59 m59) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v59)) (put12 _ _)
  let m60 := advanceRegister c.base 59 m59 .x12 (a+1)
  obtain ⟨h59,l60⟩ := l59.writeReg (j:=60) e .x12 (a+1) rfl (by decide) rfl add59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  have v60 : m60.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [m60,m59,m58,m57,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m56,sp,arg,xreg,state,value,limit]
  have ex60 := execute_srli (prepared c.base 60 m60) _ (.Regidx 14) (.Regidx 14) (w)
    (reg14 _ _ ((prepare_read (by decide)).trans v60)) (put14 _ _)
  let m61 := advanceRegister c.base 60 m60 .x14 (w >>> 7)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x14 (w >>> 7) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  let m62 := redirect c.base 61 56 m61
  obtain ⟨h61,l62⟩ := l61.taken (j:=56) e (branch61 e l61)
  have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
  refine ⟨m62,r56 ( r57 ( r58 ( r59 ( r60 ( r61 ( .done _)))))),⟨l62,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=(w ||| 128).truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m62,m61,m60,m59,m58,m57,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m56,sp,arg,xreg,state,value,limit]

end Libp2p.GSSendMsg.RISCV64
