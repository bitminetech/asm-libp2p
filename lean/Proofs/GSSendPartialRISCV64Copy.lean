import Proofs.GSSendPartialRISCV64ByteRead
import Proofs.GSSendPartialSlices
import Proofs.GSSendPartialRISCV64Fill
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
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

variable {d : Word} {c : Call} {p : Mapping} {s t u : Machine}



open MsPut.RISCV64 (writeByte byte_congr)

structure Copying (d : Word) (c : Call) (p : Mapping) (s t : Machine) (src a n : Word) (m : Machine) : Prop where
  live : Live c p s t 44
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some d
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some c.eventPtr
  fromPtr : t.regs.get? .x14 = some (src)
  left : t.regs.get? .x15 = some (n)
  mem : t.mem = (m).mem

structure Queued (d : Word) (c : Call) (p : Mapping) (s t : Machine) (a : Word) (m : Machine) : Prop where
  live : Live c p s t 51
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some d
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some c.eventPtr
  mem : t.mem = (m).mem


theorem copyEnd (e : Boundary c p s) {src a : Word} {m : Machine}
    (h : Copying d c p s t src a 0 m) :
    ∃ u, Segment c.base c.caller t (copyDone c) u ∧ Queued d c p s u a m := by
  let m44 := t
  obtain ⟨l44,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch44 e l44 left
  dsimp only at ex
  rw [if_pos (show (0 : Word) = 0#64 from rfl)] at ex
  let m45 := redirect c.base 44 51 m44
  obtain ⟨h44,l45⟩ := l44.taken (j:=51) e ex
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  refine ⟨m45,r44 ( .done _),⟨l45,?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m45,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m44,sp,arg,xreg,state]

theorem copyStep (e : Boundary c p s) (nz : place c.q ≠ 0) {src a n : Word} {m : Machine} {x : Byte}
    (h : Copying d c p s t src a n m) (pos : n ≠ 0) (fit : c.payload a)
    (input : c.sourceByte src) (data : (p.view t).byteAt src = x) :
    ∃ u, Segment c.base c.caller t (copyByte c src a) u ∧
      Copying d c p s u (src+1) (a+1) (n-1) (writeByte p m a x) := by
  let m44 := t
  obtain ⟨l44,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch44 e l44 left
  dsimp only at ex
  rw [if_neg (show n ≠ 0#64 from pos)] at ex
  let m45 := proceed c.base 44 m44
  obtain ⟨h44,l45⟩ := l44.fall (j:=45) e rfl ex
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  let m46 := advanceRegister c.base 45 m45 .x16 (x.setWidth 64)
  have ptr45 : m45.regs.get? .x14 = some src := by
    simp (disch := decide) only [m45,proceeded,m44,fromPtr]
  have v45 : (p.view m45).byteAt src = x := data
  obtain ⟨r45,l46⟩ := byteRead e l45 input v45 ptr45
  have ptr46 : m46.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m46,m45,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m44,xreg]
  have src46 : m46.regs.get? .x16 = some (x.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  let m47 := stored c p 46 m46 a ((x.setWidth 64).truncate 8)
  obtain ⟨h46,l47⟩ := byteWrite e (j:=47) (v:=x.setWidth 64) l46 fit ptr46 (.Regidx 16)
    (reg16 _ _ ((prepare_read (by decide)).trans src46)) rfl rfl nz
  have r46 : Recorded c (event c.base 46 (some (a,1))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr46];simp
  have v47 : m47.regs.get? .x14 = some (src) := by
    simp (disch := decide) only [m47,m46,m45,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m44,fromPtr]
  have add47 := Observed.RISCV64.execute_addi (prepared c.base 47 m47) _
    (.Regidx 14) (.Regidx 14) (1) (src) (reg14 _ _ ((prepare_read (by decide)).trans v47)) (put14 _ _)
  let m48 := advanceRegister c.base 47 m47 .x14 (src+1)
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x14 (src+1) rfl (by decide) rfl add47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  have v48 : m48.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m48,m47,m46,m45,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m44,xreg]
  have add48 := Observed.RISCV64.execute_addi (prepared c.base 48 m48) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v48)) (put12 _ _)
  let m49 := advanceRegister c.base 48 m48 .x12 (a+1)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x12 (a+1) rfl (by decide) rfl add48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have v49 : m49.regs.get? .x15 = some (n) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m44,left]
  have add49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _
    (.Regidx 15) (.Regidx 15) (-1) (n) (reg15 _ _ ((prepare_read (by decide)).trans v49)) (put15 _ _)
  have dec : n + sign_extend (m:=64) (-1#12) = n - 1 := by rw [BitVec.sub_eq_add_neg];rfl
  erw [dec] at add49
  let m50 := advanceRegister c.base 49 m49 .x15 (n-1)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x15 (n-1) rfl (by decide) rfl add49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  let m51 := redirect c.base 50 44 m50
  obtain ⟨h50,l51⟩ := l50.taken (j:=44) e (branch50 e l50)
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have same : m51.mem = (writeByte p m a x).mem := by
    change (writeByte p t a ((x.setWidth 64).truncate 8)).mem = _
    simpa using byte_congr (p:=p) (a:=a) (v:=x) mem
  refine ⟨m51,r44 ( r45 ( r46 ( r47 ( r48 ( r49 ( r50 ( .done _))))))),⟨l51,?_, ?_, ?_, ?_, ?_, ?_, same⟩⟩
  all_goals simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m44,sp,arg,state]

end Libp2p.GSSendPartial.RISCV64
