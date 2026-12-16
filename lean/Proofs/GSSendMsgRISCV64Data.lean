import Proofs.GSSendMsgRISCV64DataRead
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

theorem dataEnd (e : Boundary c p s) {src a : Word} {m : Machine}
    (h : Moving c p s t src a 0 m) :
    ∃ u, Segment c.base c.caller t (dataDone c) u ∧ Moved c p s u a m := by
  let m42 := t
  obtain ⟨l42,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch42 e l42 left
  dsimp only at ex
  rw [if_pos (show (0 : Word) = 0#64 from rfl)] at ex
  let m43 := redirect c.base 42 49 m42
  obtain ⟨h42,l43⟩ := l42.taken (j:=49) e ex
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  refine ⟨m43,r42 ( .done _),⟨l43,?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m43,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m42,sp,arg,xreg,state]

theorem dataStep (e : Boundary c p s) (nz : place c.q ≠ 0) {src a n : Word} {m : Machine} {x : Byte}
    (h : Moving c p s t src a n m) (pos : n ≠ 0) (fit : c.payload a)
    (input : c.sourceByte src) (data : (p.view t).byteAt src = x) :
    ∃ u, Segment c.base c.caller t (dataByte c src a) u ∧
      Moving c p s u (src+1) (a+1) (n-1) (writeByte p m a x) := by
  let m42 := t
  obtain ⟨l42,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch42 e l42 left
  dsimp only at ex
  rw [if_neg (show n ≠ 0#64 from pos)] at ex
  let m43 := proceed c.base 42 m42
  obtain ⟨h42,l43⟩ := l42.fall (j:=43) e rfl ex
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  let m44 := advanceRegister c.base 43 m43 .x16 (x.setWidth 64)
  have ptr43 : m43.regs.get? .x14 = some src := by
    simp (disch := decide) only [m43,proceeded,m42,fromPtr]
  have v43 : (p.view m43).byteAt src = x := data
  obtain ⟨r43,l44⟩ := contentRead e l43 input v43 ptr43
  have ptr44 : m44.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m44,m43,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m42,xreg]
  have src44 : m44.regs.get? .x16 = some (x.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  let m45 := stored c p 44 m44 a ((x.setWidth 64).truncate 8)
  obtain ⟨h44,l45⟩ := byteWrite e (j:=45) (v:=x.setWidth 64) l44 fit ptr44 (.Regidx 16)
    (reg16 _ _ ((prepare_read (by decide)).trans src44)) rfl rfl nz
  have r44 : Recorded c (event c.base 44 (some (a,1))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr44];simp
  have v45 : m45.regs.get? .x14 = some (src) := by
    simp (disch := decide) only [m45,m44,m43,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m42,fromPtr]
  have add45 := Observed.RISCV64.execute_addi (prepared c.base 45 m45) _
    (.Regidx 14) (.Regidx 14) (1) (src) (reg14 _ _ ((prepare_read (by decide)).trans v45)) (put14 _ _)
  let m46 := advanceRegister c.base 45 m45 .x14 (src+1)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x14 (src+1) rfl (by decide) rfl add45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have v46 : m46.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m46,m45,m44,m43,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m42,xreg]
  have add46 := Observed.RISCV64.execute_addi (prepared c.base 46 m46) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v46)) (put12 _ _)
  let m47 := advanceRegister c.base 46 m46 .x12 (a+1)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x12 (a+1) rfl (by decide) rfl add46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have v47 : m47.regs.get? .x15 = some (n) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m42,left]
  have add47 := Observed.RISCV64.execute_addi (prepared c.base 47 m47) _
    (.Regidx 15) (.Regidx 15) (-1) (n) (reg15 _ _ ((prepare_read (by decide)).trans v47)) (put15 _ _)
  have dec : n + sign_extend (m:=64) (-1#12) = n - 1 := by rw [BitVec.sub_eq_add_neg];rfl
  erw [dec] at add47
  let m48 := advanceRegister c.base 47 m47 .x15 (n-1)
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x15 (n-1) rfl (by decide) rfl add47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  let m49 := redirect c.base 48 42 m48
  obtain ⟨h48,l49⟩ := l48.taken (j:=42) e (branch48 e l48)
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have same : m49.mem = (writeByte p m a x).mem := by
    change (writeByte p t a ((x.setWidth 64).truncate 8)).mem = _
    simpa using byte_congr (p:=p) (a:=a) (v:=x) mem
  refine ⟨m49,r42 ( r43 ( r44 ( r45 ( r46 ( r47 ( r48 ( .done _))))))),⟨l49,?_, ?_, ?_, ?_, ?_, ?_, same⟩⟩
  all_goals simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m42,sp,arg,state]

end Libp2p.GSSendMsg.RISCV64
