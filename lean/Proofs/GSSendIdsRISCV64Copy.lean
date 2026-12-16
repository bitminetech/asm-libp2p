import Proofs.GSSendIdsRISCV64ByteRead
import Proofs.GSSendIdsSlices
import Proofs.GSSendIdsRISCV64Fill
noncomputable section
namespace Libp2p.GSSendIds.RISCV64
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
  live : Live c p s t 40
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some d
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some c.state
  fromPtr : t.regs.get? .x14 = some (src)
  left : t.regs.get? .x15 = some (n)
  mem : t.mem = (m).mem

structure Queued (d : Word) (c : Call) (p : Mapping) (s t : Machine) (a : Word) (m : Machine) : Prop where
  live : Live c p s t 47
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some d
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some c.state
  mem : t.mem = (m).mem


theorem copyEnd (e : Boundary c p s) {src a : Word} {m : Machine}
    (h : Copying d c p s t src a 0 m) :
    ∃ u, Segment c.base c.caller t (copyDone c) u ∧ Queued d c p s u a m := by
  let m40 := t
  obtain ⟨l40,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch40 e l40 left
  dsimp only at ex
  rw [if_pos (show (0 : Word) = 0#64 from rfl)] at ex
  let m41 := redirect c.base 40 47 m40
  obtain ⟨h40,l41⟩ := l40.taken (j:=47) e ex
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  refine ⟨m41,r40 ( .done _),⟨l41,?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m41,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m40,sp,arg,xreg,state]

theorem copyStep (e : Boundary c p s) (nz : place c.q ≠ 0) {src a n : Word} {m : Machine} {x : Byte}
    (h : Copying d c p s t src a n m) (pos : n ≠ 0) (fit : c.payload a)
    (input : c.sourceByte src) (data : (p.view t).byteAt src = x) :
    ∃ u, Segment c.base c.caller t (copyByte c src a) u ∧
      Copying d c p s u (src+1) (a+1) (n-1) (writeByte p m a x) := by
  let m40 := t
  obtain ⟨l40,sp,arg,xreg,state,fromPtr,left,mem⟩ := h
  have ex := branch40 e l40 left
  dsimp only at ex
  rw [if_neg (show n ≠ 0#64 from pos)] at ex
  let m41 := proceed c.base 40 m40
  obtain ⟨h40,l41⟩ := l40.fall (j:=41) e rfl ex
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  let m42 := advanceRegister c.base 41 m41 .x16 (x.setWidth 64)
  have ptr41 : m41.regs.get? .x14 = some src := by
    simp (disch := decide) only [m41,proceeded,m40,fromPtr]
  have v41 : (p.view m41).byteAt src = x := data
  obtain ⟨r41,l42⟩ := byteRead e l41 input v41 ptr41
  have ptr42 : m42.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m42,m41,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m40,xreg]
  have src42 : m42.regs.get? .x16 = some (x.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  let m43 := stored c p 42 m42 a ((x.setWidth 64).truncate 8)
  obtain ⟨h42,l43⟩ := byteWrite e (j:=43) (v:=x.setWidth 64) l42 fit ptr42 (.Regidx 16)
    (reg16 _ _ ((prepare_read (by decide)).trans src42)) rfl rfl nz
  have r42 : Recorded c (event c.base 42 (some (a,1))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr42];simp
  have v43 : m43.regs.get? .x14 = some (src) := by
    simp (disch := decide) only [m43,m42,m41,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m40,fromPtr]
  have add43 := Observed.RISCV64.execute_addi (prepared c.base 43 m43) _
    (.Regidx 14) (.Regidx 14) (1) (src) (reg14 _ _ ((prepare_read (by decide)).trans v43)) (put14 _ _)
  let m44 := advanceRegister c.base 43 m43 .x14 (src+1)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x14 (src+1) rfl (by decide) rfl add43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have v44 : m44.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m44,m43,m42,m41,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m40,xreg]
  have add44 := Observed.RISCV64.execute_addi (prepared c.base 44 m44) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v44)) (put12 _ _)
  let m45 := advanceRegister c.base 44 m44 .x12 (a+1)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x12 (a+1) rfl (by decide) rfl add44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have v45 : m45.regs.get? .x15 = some (n) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m40,left]
  have add45 := Observed.RISCV64.execute_addi (prepared c.base 45 m45) _
    (.Regidx 15) (.Regidx 15) (-1) (n) (reg15 _ _ ((prepare_read (by decide)).trans v45)) (put15 _ _)
  have dec : n + sign_extend (m:=64) (-1#12) = n - 1 := by rw [BitVec.sub_eq_add_neg];rfl
  erw [dec] at add45
  let m46 := advanceRegister c.base 45 m45 .x15 (n-1)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x15 (n-1) rfl (by decide) rfl add45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  let m47 := redirect c.base 46 40 m46
  obtain ⟨h46,l47⟩ := l46.taken (j:=40) e (branch46 e l46)
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have same : m47.mem = (writeByte p m a x).mem := by
    change (writeByte p t a ((x.setWidth 64).truncate 8)).mem = _
    simpa using byte_congr (p:=p) (a:=a) (v:=x) mem
  refine ⟨m47,r40 ( r41 ( r42 ( r43 ( r44 ( r45 ( r46 ( .done _))))))),⟨l47,?_, ?_, ?_, ?_, ?_, ?_, same⟩⟩
  all_goals simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m40,sp,arg,state]

end Libp2p.GSSendIds.RISCV64
