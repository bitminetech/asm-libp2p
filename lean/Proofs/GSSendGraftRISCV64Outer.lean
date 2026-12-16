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

theorem outerLastRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 31 a w m) (fit : c.payload a) (size : w < 128) :
    ∃ u, Segment c.base c.caller t (outerLast c a) u ∧
      Writing c p s u 39 (a+1) w (writeByte p m a (w.truncate 8)) := by
  let m31 := t
  obtain ⟨l31,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch31 e l31 value limit
  dsimp only at ex
  rw [if_pos size] at ex
  let m37 := redirect c.base 31 37 m31
  obtain ⟨h31,l37⟩ := l31.taken (j:=37) e ex
  have r31 : Recorded c (event c.base 31) m31 m37 := h31.recorded rfl
  have ptr37 : m37.regs.get? .x12 = some a := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m37,m31,sp,arg,xreg,state,value,limit]
  have src37 : m37.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m37,m31,sp,arg,xreg,state,value,limit]
  let m38 := stored c p 37 m37 a ((w).truncate 8)
  obtain ⟨h37,l38⟩ := byteWrite e (j:=38) (v:=w) l37 fit ptr37 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src37)) rfl rfl nz
  have r37 : Recorded c (event c.base 37 (some (a,1))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr37]; simp
  have v38 : m38.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m38,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m37,m31,sp,arg,xreg,state,value,limit]
  have add38 := Observed.RISCV64.execute_addi (prepared c.base 38 m38) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v38)) (put12 _ _)
  let m39 := advanceRegister c.base 38 m38 .x12 (a+1)
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x12 (a+1) rfl (by decide) rfl add38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  refine ⟨m39,r31 (r37 ( r38 ( .done _))),⟨l39,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=w.truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m39,m38,m37,m31,sp,arg,xreg,state,value,limit,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known]

theorem outerMoreRun (e : Boundary c p s) (nz : place c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 31 a w m) (fit : c.payload a) (size : ¬w < 128) :
    ∃ u, Segment c.base c.caller t (outerMore c a) u ∧
      Writing c p s u 31 (a+1) (w >>> 7) (writeByte p m a ((w ||| 128).truncate 8)) := by
  let m31 := t
  obtain ⟨l31,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch31 e l31 value limit
  dsimp only at ex
  rw [if_neg size] at ex
  let m32 := proceed c.base 31 m31
  obtain ⟨h31,l32⟩ := l31.fall (j:=32) e rfl ex
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have val : m32.regs.get? .x14 = some w := (proceeded _ _ _ _ (by decide) (by decide)).trans value
  have ori := execute_ori (prepared c.base 32 m32) _ (.Regidx 14) (.Regidx 15) 128 w
    (reg14 _ _ ((prepare_read (by decide)).trans val)) (put15 _ _)
  let m33 := advanceRegister c.base 32 m32 .x15 (w ||| 128)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x15 (w ||| 128) rfl (by decide) rfl ori
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have ptr33 : m33.regs.get? .x12 = some a := by
    simp (disch := decide) only [m33,m32,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m31,sp,arg,xreg,state,value,limit]
  have src33 : m33.regs.get? .x15 = some ((w ||| 128)) := by
    simp (disch := decide) only [m33,m32,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m31,sp,arg,xreg,state,value,limit]
  let m34 := stored c p 33 m33 a (((w ||| 128)).truncate 8)
  obtain ⟨h33,l34⟩ := byteWrite e (j:=34) (v:=(w ||| 128)) l33 fit ptr33 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans src33)) rfl rfl nz
  have r33 : Recorded c (event c.base 33 (some (a,1))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr33]; simp
  have v34 : m34.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m34,m33,m32,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m31,sp,arg,xreg,state,value,limit]
  have add34 := Observed.RISCV64.execute_addi (prepared c.base 34 m34) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v34)) (put12 _ _)
  let m35 := advanceRegister c.base 34 m34 .x12 (a+1)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x12 (a+1) rfl (by decide) rfl add34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have v35 : m35.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [m35,m34,m33,m32,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m31,sp,arg,xreg,state,value,limit]
  have ex35 := execute_srli (prepared c.base 35 m35) _ (.Regidx 14) (.Regidx 14) (w)
    (reg14 _ _ ((prepare_read (by decide)).trans v35)) (put14 _ _)
  let m36 := advanceRegister c.base 35 m35 .x14 (w >>> 7)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x14 (w >>> 7) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  let m37 := redirect c.base 36 31 m36
  obtain ⟨h36,l37⟩ := l36.taken (j:=31) e (branch36 e l36)
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  refine ⟨m37,r31 ( r32 ( r33 ( r34 ( r35 ( r36 ( .done _)))))),⟨l37,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=(w ||| 128).truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m37,m36,m35,m34,m33,m32,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m31,sp,arg,xreg,state,value,limit]

end Libp2p.GSSendGraft.RISCV64
