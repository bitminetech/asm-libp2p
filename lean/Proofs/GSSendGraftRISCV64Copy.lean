import Proofs.GSSendGraftRISCV64ByteRead
import Proofs.GSSendGraftRISCV64Write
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
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open MsPut.RISCV64 (writeByte byte_congr)

theorem copyEnd (e : Boundary c p s) {src a : Word} {m : Machine}
    (h : Copying c p s t src a 0 m) :
    ∃ u, Segment c.base c.caller t (copyDone c) u ∧ Queued c p s u a m := by
  let m57 := t
  obtain ⟨l57,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch57 e l57 left
  dsimp only at ex
  rw [if_pos (show (0 : Word) = 0#64 from rfl)] at ex
  let m58 := redirect c.base 57 64 m57
  obtain ⟨h57,l58⟩ := l57.taken (j:=64) e ex
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  refine ⟨m58,r57 ( .done _),⟨l58,?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m58,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m57,sp,arg,xreg,state]

theorem copyStep (e : Boundary c p s) (nz : place c.q ≠ 0) {src a n : Word} {m : Machine} {x : Byte}
    (h : Copying c p s t src a n m) (pos : n ≠ 0) (fit : c.payload a)
    (input : c.sourceByte src) (data : (p.view t).byteAt src = x) :
    ∃ u, Segment c.base c.caller t (copyByte c src a) u ∧
      Copying c p s u (src+1) (a+1) (n-1) (writeByte p m a x) := by
  let m57 := t
  obtain ⟨l57,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch57 e l57 left
  dsimp only at ex
  rw [if_neg (show n ≠ 0#64 from pos)] at ex
  let m58 := proceed c.base 57 m57
  obtain ⟨h57,l58⟩ := l57.fall (j:=58) e rfl ex
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  let m59 := advanceRegister c.base 58 m58 .x16 (x.setWidth 64)
  have ptr58 : m58.regs.get? .x14 = some src := by
    simp (disch := decide) only [m58,proceeded,m57,fromPtr]
  have v58 : (p.view m58).byteAt src = x := data
  obtain ⟨r58,l59⟩ := byteRead e l58 input v58 ptr58
  have ptr59 : m59.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m59,m58,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m57,xreg]
  have src59 : m59.regs.get? .x16 = some (x.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  let m60 := stored c p 59 m59 a ((x.setWidth 64).truncate 8)
  obtain ⟨h59,l60⟩ := byteWrite e (j:=60) (v:=x.setWidth 64) l59 fit ptr59 (.Regidx 16)
    (reg16 _ _ ((prepare_read (by decide)).trans src59)) rfl rfl nz
  have r59 : Recorded c (event c.base 59 (some (a,1))) m59 m60 := by
    apply h59.recorded
    change event c.base 59 ((m59.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr59];simp
  have v60 : m60.regs.get? .x14 = some (src) := by
    simp (disch := decide) only [m60,m59,m58,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m57,fromPtr]
  have add60 := Observed.RISCV64.execute_addi (prepared c.base 60 m60) _
    (.Regidx 14) (.Regidx 14) (1) (src) (reg14 _ _ ((prepare_read (by decide)).trans v60)) (put14 _ _)
  let m61 := advanceRegister c.base 60 m60 .x14 (src+1)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x14 (src+1) rfl (by decide) rfl add60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have v61 : m61.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m61,m60,m59,m58,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m57,xreg]
  have add61 := Observed.RISCV64.execute_addi (prepared c.base 61 m61) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v61)) (put12 _ _)
  let m62 := advanceRegister c.base 61 m61 .x12 (a+1)
  obtain ⟨h61,l62⟩ := l61.writeReg (j:=62) e .x12 (a+1) rfl (by decide) rfl add61
  have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
  have v62 : m62.regs.get? .x15 = some (n) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m57,left]
  have add62 := Observed.RISCV64.execute_addi (prepared c.base 62 m62) _
    (.Regidx 15) (.Regidx 15) (-1) (n) (reg15 _ _ ((prepare_read (by decide)).trans v62)) (put15 _ _)
  have dec : n + sign_extend (m:=64) (-1#12) = n - 1 := by rw [BitVec.sub_eq_add_neg];rfl
  erw [dec] at add62
  let m63 := advanceRegister c.base 62 m62 .x15 (n-1)
  obtain ⟨h62,l63⟩ := l62.writeReg (j:=63) e .x15 (n-1) rfl (by decide) rfl add62
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
  let m64 := redirect c.base 63 57 m63
  obtain ⟨h63,l64⟩ := l63.taken (j:=57) e (branch63 e l63)
  have r63 : Recorded c (event c.base 63) m63 m64 := h63.recorded rfl
  have same : m64.mem = (writeByte p m a x).mem := by
    change (writeByte p t a ((x.setWidth 64).truncate 8)).mem = _
    simpa using byte_congr (p:=p) (a:=a) (v:=x) mem
  refine ⟨m64,r57 ( r58 ( r59 ( r60 ( r61 ( r62 ( r63 ( .done _))))))),⟨l64,?_, ?_, ?_, ?_, ?_, ?_, same⟩⟩
  all_goals simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m57,sp,arg,state]

end Libp2p.GSSendGraft.RISCV64
