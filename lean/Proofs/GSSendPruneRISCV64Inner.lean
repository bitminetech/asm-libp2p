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

theorem innerLastRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 50 a w m) (fit : c.payload a) (size : w < 128) :
    ∃ u, Segment c.base c.caller t (innerLast c a) u ∧
      Writing c p s u 58 (a+1) w (writeByte p m a (w.truncate 8)) := by
  let m50 := t
  obtain ⟨l50,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch50 e l50 value limit
  dsimp only at ex
  rw [if_pos size] at ex
  let m56 := redirect c.base 50 56 m50
  obtain ⟨h50,l56⟩ := l50.taken (j:=56) e ex
  have r50 : Recorded c (event c.base 50) m50 m56 := h50.recorded rfl
  have ptr56 : m56.regs.get? .x12 = some a := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m56,m50,sp,arg,xreg,state,value,limit]
  have src56 : m56.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m56,m50,sp,arg,xreg,state,value,limit]
  let m57 := stored c p 56 m56 a ((w).truncate 8)
  obtain ⟨h56,l57⟩ := byteWrite e (j:=57) (v:=w) l56 fit ptr56 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src56)) rfl rfl nz
  have r56 : Recorded c (event c.base 56 (some (a,1))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr56]; simp
  have v57 : m57.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m57,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m56,m50,sp,arg,xreg,state,value,limit]
  have add57 := Observed.RISCV64.execute_addi (prepared c.base 57 m57) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v57)) (put12 _ _)
  let m58 := advanceRegister c.base 57 m57 .x12 (a+1)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x12 (a+1) rfl (by decide) rfl add57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  refine ⟨m58,r50 (r56 ( r57 ( .done _))),⟨l58,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=w.truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m58,m57,m56,m50,sp,arg,xreg,state,value,limit,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known]

theorem innerMoreRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 50 a w m) (fit : c.payload a) (size : ¬w < 128) :
    ∃ u, Segment c.base c.caller t (innerMore c a) u ∧
      Writing c p s u 50 (a+1) (w >>> 7) (writeByte p m a ((w ||| 128).truncate 8)) := by
  let m50 := t
  obtain ⟨l50,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch50 e l50 value limit
  dsimp only at ex
  rw [if_neg size] at ex
  let m51 := proceed c.base 50 m50
  obtain ⟨h50,l51⟩ := l50.fall (j:=51) e rfl ex
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have val : m51.regs.get? .x14 = some w := (proceeded _ _ _ _ (by decide) (by decide)).trans value
  have ori := execute_ori (prepared c.base 51 m51) _ (.Regidx 14) (.Regidx 15) 128 w
    (reg14 _ _ ((prepare_read (by decide)).trans val)) (put15 _ _)
  let m52 := advanceRegister c.base 51 m51 .x15 (w ||| 128)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x15 (w ||| 128) rfl (by decide) rfl ori
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have ptr52 : m52.regs.get? .x12 = some a := by
    simp (disch := decide) only [m52,m51,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m50,sp,arg,xreg,state,value,limit]
  have src52 : m52.regs.get? .x15 = some ((w ||| 128)) := by
    simp (disch := decide) only [m52,m51,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m50,sp,arg,xreg,state,value,limit]
  let m53 := stored c p 52 m52 a (((w ||| 128)).truncate 8)
  obtain ⟨h52,l53⟩ := byteWrite e (j:=53) (v:=(w ||| 128)) l52 fit ptr52 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans src52)) rfl rfl nz
  have r52 : Recorded c (event c.base 52 (some (a,1))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr52]; simp
  have v53 : m53.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m53,m52,m51,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m50,sp,arg,xreg,state,value,limit]
  have add53 := Observed.RISCV64.execute_addi (prepared c.base 53 m53) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v53)) (put12 _ _)
  let m54 := advanceRegister c.base 53 m53 .x12 (a+1)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x12 (a+1) rfl (by decide) rfl add53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have v54 : m54.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [m54,m53,m52,m51,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m50,sp,arg,xreg,state,value,limit]
  have ex54 := execute_srli (prepared c.base 54 m54) _ (.Regidx 14) (.Regidx 14) (w)
    (reg14 _ _ ((prepare_read (by decide)).trans v54)) (put14 _ _)
  let m55 := advanceRegister c.base 54 m54 .x14 (w >>> 7)
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x14 (w >>> 7) rfl (by decide) rfl ex54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  let m56 := redirect c.base 55 50 m55
  obtain ⟨h55,l56⟩ := l55.taken (j:=50) e (branch55 e l55)
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  refine ⟨m56,r50 ( r51 ( r52 ( r53 ( r54 ( r55 ( .done _)))))),⟨l56,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=(w ||| 128).truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m56,m55,m54,m53,m52,m51,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m50,sp,arg,xreg,state,value,limit]

end Libp2p.GSSendPrune.RISCV64
