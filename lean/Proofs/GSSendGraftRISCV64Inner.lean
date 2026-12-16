import Proofs.GSSendGraftRISCV64Held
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


open GSRpc (writes emit)
open MsPut.RISCV64 (writeByte byte_congr)

theorem innerLastRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 45 a w m) (fit : c.payload a) (size : w < 128) :
    ∃ u, Segment c.base c.caller t (innerLast c a) u ∧
      Writing c p s u 53 (a+1) w (writeByte p m a (w.truncate 8)) := by
  let m45 := t
  obtain ⟨l45,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch45 e l45 value limit
  dsimp only at ex
  rw [if_pos size] at ex
  let m51 := redirect c.base 45 51 m45
  obtain ⟨h45,l51⟩ := l45.taken (j:=51) e ex
  have r45 : Recorded c (event c.base 45) m45 m51 := h45.recorded rfl
  have ptr51 : m51.regs.get? .x12 = some a := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m51,m45,sp,arg,xreg,state,value,limit]
  have src51 : m51.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m51,m45,sp,arg,xreg,state,value,limit]
  let m52 := stored c p 51 m51 a ((w).truncate 8)
  obtain ⟨h51,l52⟩ := byteWrite e (j:=52) (v:=w) l51 fit ptr51 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src51)) rfl rfl nz
  have r51 : Recorded c (event c.base 51 (some (a,1))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr51]; simp
  have v52 : m52.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m52,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m51,m45,sp,arg,xreg,state,value,limit]
  have add52 := Observed.RISCV64.execute_addi (prepared c.base 52 m52) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v52)) (put12 _ _)
  let m53 := advanceRegister c.base 52 m52 .x12 (a+1)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x12 (a+1) rfl (by decide) rfl add52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  refine ⟨m53,r45 (r51 ( r52 ( .done _))),⟨l53,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=w.truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m53,m52,m51,m45,sp,arg,xreg,state,value,limit,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known]

theorem innerMoreRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 45 a w m) (fit : c.payload a) (size : ¬w < 128) :
    ∃ u, Segment c.base c.caller t (innerMore c a) u ∧
      Writing c p s u 45 (a+1) (w >>> 7) (writeByte p m a ((w ||| 128).truncate 8)) := by
  let m45 := t
  obtain ⟨l45,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch45 e l45 value limit
  dsimp only at ex
  rw [if_neg size] at ex
  let m46 := proceed c.base 45 m45
  obtain ⟨h45,l46⟩ := l45.fall (j:=46) e rfl ex
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have val : m46.regs.get? .x14 = some w := (proceeded _ _ _ _ (by decide) (by decide)).trans value
  have ori := execute_ori (prepared c.base 46 m46) _ (.Regidx 14) (.Regidx 15) 128 w
    (reg14 _ _ ((prepare_read (by decide)).trans val)) (put15 _ _)
  let m47 := advanceRegister c.base 46 m46 .x15 (w ||| 128)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x15 (w ||| 128) rfl (by decide) rfl ori
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have ptr47 : m47.regs.get? .x12 = some a := by
    simp (disch := decide) only [m47,m46,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m45,sp,arg,xreg,state,value,limit]
  have src47 : m47.regs.get? .x15 = some ((w ||| 128)) := by
    simp (disch := decide) only [m47,m46,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m45,sp,arg,xreg,state,value,limit]
  let m48 := stored c p 47 m47 a (((w ||| 128)).truncate 8)
  obtain ⟨h47,l48⟩ := byteWrite e (j:=48) (v:=(w ||| 128)) l47 fit ptr47 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans src47)) rfl rfl nz
  have r47 : Recorded c (event c.base 47 (some (a,1))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr47]; simp
  have v48 : m48.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m48,m47,m46,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m45,sp,arg,xreg,state,value,limit]
  have add48 := Observed.RISCV64.execute_addi (prepared c.base 48 m48) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v48)) (put12 _ _)
  let m49 := advanceRegister c.base 48 m48 .x12 (a+1)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x12 (a+1) rfl (by decide) rfl add48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have v49 : m49.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [m49,m48,m47,m46,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m45,sp,arg,xreg,state,value,limit]
  have ex49 := execute_srli (prepared c.base 49 m49) _ (.Regidx 14) (.Regidx 14) (w)
    (reg14 _ _ ((prepare_read (by decide)).trans v49)) (put14 _ _)
  let m50 := advanceRegister c.base 49 m49 .x14 (w >>> 7)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x14 (w >>> 7) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  let m51 := redirect c.base 50 45 m50
  obtain ⟨h50,l51⟩ := l50.taken (j:=45) e (branch50 e l50)
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  refine ⟨m51,r45 ( r46 ( r47 ( r48 ( r49 ( r50 ( .done _)))))),⟨l51,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=(w ||| 128).truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m51,m50,m49,m48,m47,m46,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m45,sp,arg,xreg,state,value,limit]

end Libp2p.GSSendGraft.RISCV64
