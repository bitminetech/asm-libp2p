import Proofs.GSSendPruneRISCV64ByteRead
import Proofs.GSSendPruneRISCV64Write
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
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open MsPut.RISCV64 (writeByte byte_congr)

theorem copyEnd (e : Boundary c p s) {src a : Word} {m : Machine}
    (h : Copying c p s t src a 0 m) :
    ∃ u, Segment c.base c.caller t (copyDone c) u ∧ Queued c p s u a m := by
  let m62 := t
  obtain ⟨l62,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch62 e l62 left
  dsimp only at ex
  rw [if_pos (show (0 : Word) = 0#64 from rfl)] at ex
  let m63 := redirect c.base 62 69 m62
  obtain ⟨h62,l63⟩ := l62.taken (j:=69) e ex
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
  refine ⟨m63,r62 ( .done _),⟨l63,?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m63,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m62,sp,arg,xreg,state]

theorem copyStep (e : Boundary c p s) (nz : place c.q ≠ 0) {src a n : Word} {m : Machine} {x : Byte}
    (h : Copying c p s t src a n m) (pos : n ≠ 0) (fit : c.payload a)
    (input : c.sourceByte src) (data : (p.view t).byteAt src = x) :
    ∃ u, Segment c.base c.caller t (copyByte c src a) u ∧
      Copying c p s u (src+1) (a+1) (n-1) (writeByte p m a x) := by
  let m62 := t
  obtain ⟨l62,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch62 e l62 left
  dsimp only at ex
  rw [if_neg (show n ≠ 0#64 from pos)] at ex
  let m63 := proceed c.base 62 m62
  obtain ⟨h62,l63⟩ := l62.fall (j:=63) e rfl ex
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
  let m64 := advanceRegister c.base 63 m63 .x16 (x.setWidth 64)
  have ptr63 : m63.regs.get? .x14 = some src := by
    simp (disch := decide) only [m63,proceeded,m62,fromPtr]
  have v63 : (p.view m63).byteAt src = x := data
  obtain ⟨r63,l64⟩ := byteRead e l63 input v63 ptr63
  have ptr64 : m64.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m64,m63,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m62,xreg]
  have src64 : m64.regs.get? .x16 = some (x.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  let m65 := stored c p 64 m64 a ((x.setWidth 64).truncate 8)
  obtain ⟨h64,l65⟩ := byteWrite e (j:=65) (v:=x.setWidth 64) l64 fit ptr64 (.Regidx 16)
    (reg16 _ _ ((prepare_read (by decide)).trans src64)) rfl rfl nz
  have r64 : Recorded c (event c.base 64 (some (a,1))) m64 m65 := by
    apply h64.recorded
    change event c.base 64 ((m64.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr64];simp
  have v65 : m65.regs.get? .x14 = some (src) := by
    simp (disch := decide) only [m65,m64,m63,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m62,fromPtr]
  have add65 := Observed.RISCV64.execute_addi (prepared c.base 65 m65) _
    (.Regidx 14) (.Regidx 14) (1) (src) (reg14 _ _ ((prepare_read (by decide)).trans v65)) (put14 _ _)
  let m66 := advanceRegister c.base 65 m65 .x14 (src+1)
  obtain ⟨h65,l66⟩ := l65.writeReg (j:=66) e .x14 (src+1) rfl (by decide) rfl add65
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  have v66 : m66.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m66,m65,m64,m63,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m62,xreg]
  have add66 := Observed.RISCV64.execute_addi (prepared c.base 66 m66) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v66)) (put12 _ _)
  let m67 := advanceRegister c.base 66 m66 .x12 (a+1)
  obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x12 (a+1) rfl (by decide) rfl add66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  have v67 : m67.regs.get? .x15 = some (n) := by
    simp (disch := decide) only [m67,m66,m65,m64,m63,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m62,left]
  have add67 := Observed.RISCV64.execute_addi (prepared c.base 67 m67) _
    (.Regidx 15) (.Regidx 15) (-1) (n) (reg15 _ _ ((prepare_read (by decide)).trans v67)) (put15 _ _)
  have dec : n + sign_extend (m:=64) (-1#12) = n - 1 := by rw [BitVec.sub_eq_add_neg];rfl
  erw [dec] at add67
  let m68 := advanceRegister c.base 67 m67 .x15 (n-1)
  obtain ⟨h67,l68⟩ := l67.writeReg (j:=68) e .x15 (n-1) rfl (by decide) rfl add67
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
  let m69 := redirect c.base 68 62 m68
  obtain ⟨h68,l69⟩ := l68.taken (j:=62) e (branch68 e l68)
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have same : m69.mem = (writeByte p m a x).mem := by
    change (writeByte p t a ((x.setWidth 64).truncate 8)).mem = _
    simpa using byte_congr (p:=p) (a:=a) (v:=x) mem
  refine ⟨m69,r62 ( r63 ( r64 ( r65 ( r66 ( r67 ( r68 ( .done _))))))),⟨l69,?_, ?_, ?_, ?_, ?_, ?_, same⟩⟩
  all_goals simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m62,sp,arg,state]

end Libp2p.GSSendPrune.RISCV64
