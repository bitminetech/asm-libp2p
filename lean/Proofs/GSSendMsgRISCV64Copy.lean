import Proofs.GSSendMsgRISCV64ByteRead
import Proofs.GSSendMsgRISCV64Write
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
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open MsPut.RISCV64 (writeByte byte_congr)

theorem copyEnd (e : Boundary c p s) {src a : Word} {m : Machine}
    (h : Copying c p s t src a 0 m) :
    ∃ u, Segment c.base c.caller t (copyDone c) u ∧ Queued c p s u a m := by
  let m68 := t
  obtain ⟨l68,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch68 e l68 left
  dsimp only at ex
  rw [if_pos (show (0 : Word) = 0#64 from rfl)] at ex
  let m69 := redirect c.base 68 75 m68
  obtain ⟨h68,l69⟩ := l68.taken (j:=75) e ex
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  refine ⟨m69,r68 ( .done _),⟨l69,?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m69,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m68,sp,arg,xreg,state]

theorem copyStep (e : Boundary c p s) (nz : place c.q ≠ 0) {src a n : Word} {m : Machine} {x : Byte}
    (h : Copying c p s t src a n m) (pos : n ≠ 0) (fit : c.payload a)
    (input : c.sourceByte src) (data : (p.view t).byteAt src = x) :
    ∃ u, Segment c.base c.caller t (copyByte c src a) u ∧
      Copying c p s u (src+1) (a+1) (n-1) (writeByte p m a x) := by
  let m68 := t
  obtain ⟨l68,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch68 e l68 left
  dsimp only at ex
  rw [if_neg (show n ≠ 0#64 from pos)] at ex
  let m69 := proceed c.base 68 m68
  obtain ⟨h68,l69⟩ := l68.fall (j:=69) e rfl ex
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  let m70 := advanceRegister c.base 69 m69 .x16 (x.setWidth 64)
  have ptr69 : m69.regs.get? .x14 = some src := by
    simp (disch := decide) only [m69,proceeded,m68,fromPtr]
  have v69 : (p.view m69).byteAt src = x := data
  obtain ⟨r69,l70⟩ := byteRead e l69 input v69 ptr69
  have ptr70 : m70.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m70,m69,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m68,xreg]
  have src70 : m70.regs.get? .x16 = some (x.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  let m71 := stored c p 70 m70 a ((x.setWidth 64).truncate 8)
  obtain ⟨h70,l71⟩ := byteWrite e (j:=71) (v:=x.setWidth 64) l70 fit ptr70 (.Regidx 16)
    (reg16 _ _ ((prepare_read (by decide)).trans src70)) rfl rfl nz
  have r70 : Recorded c (event c.base 70 (some (a,1))) m70 m71 := by
    apply h70.recorded
    change event c.base 70 ((m70.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr70];simp
  have v71 : m71.regs.get? .x14 = some (src) := by
    simp (disch := decide) only [m71,m70,m69,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m68,fromPtr]
  have add71 := Observed.RISCV64.execute_addi (prepared c.base 71 m71) _
    (.Regidx 14) (.Regidx 14) (1) (src) (reg14 _ _ ((prepare_read (by decide)).trans v71)) (put14 _ _)
  let m72 := advanceRegister c.base 71 m71 .x14 (src+1)
  obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x14 (src+1) rfl (by decide) rfl add71
  have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
  have v72 : m72.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m72,m71,m70,m69,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m68,xreg]
  have add72 := Observed.RISCV64.execute_addi (prepared c.base 72 m72) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v72)) (put12 _ _)
  let m73 := advanceRegister c.base 72 m72 .x12 (a+1)
  obtain ⟨h72,l73⟩ := l72.writeReg (j:=73) e .x12 (a+1) rfl (by decide) rfl add72
  have r72 : Recorded c (event c.base 72) m72 m73 := h72.recorded rfl
  have v73 : m73.regs.get? .x15 = some (n) := by
    simp (disch := decide) only [m73,m72,m71,m70,m69,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m68,left]
  have add73 := Observed.RISCV64.execute_addi (prepared c.base 73 m73) _
    (.Regidx 15) (.Regidx 15) (-1) (n) (reg15 _ _ ((prepare_read (by decide)).trans v73)) (put15 _ _)
  have dec : n + sign_extend (m:=64) (-1#12) = n - 1 := by rw [BitVec.sub_eq_add_neg];rfl
  erw [dec] at add73
  let m74 := advanceRegister c.base 73 m73 .x15 (n-1)
  obtain ⟨h73,l74⟩ := l73.writeReg (j:=74) e .x15 (n-1) rfl (by decide) rfl add73
  have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
  let m75 := redirect c.base 74 68 m74
  obtain ⟨h74,l75⟩ := l74.taken (j:=68) e (branch74 e l74)
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  have same : m75.mem = (writeByte p m a x).mem := by
    change (writeByte p t a ((x.setWidth 64).truncate 8)).mem = _
    simpa using byte_congr (p:=p) (a:=a) (v:=x) mem
  refine ⟨m75,r68 ( r69 ( r70 ( r71 ( r72 ( r73 ( r74 ( .done _))))))),⟨l75,?_, ?_, ?_, ?_, ?_, ?_, same⟩⟩
  all_goals simp (disch := decide) only [m75,m74,m73,m72,m71,m70,m69,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m68,sp,arg,state]

end Libp2p.GSSendMsg.RISCV64
