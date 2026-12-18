import Proofs.GSRpcRISCV64Shifts
import Proofs.QuicEmitRISCV64Carry
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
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


attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_openFull (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.openFull,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l43 : Live c p s t 43 := f.live e pc
  let m43 := t
  have cond : ¬(opening g).enough := ok
  have reply : t.regs.get? .x10 = some (QEvent.status (opening g)) ∧ ((opening g).enough → loadWord p t (c.frame+128) = word (opening g).offset) := ans
  obtain ⟨status,receipt⟩ := reply
  have lhs43 : m43.regs.get? .x10 = some ((QEvent.status (opening g))) := by
    simp (disch := decide) only [m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have br43 := branch43 e l43 lhs43
  dsimp only at br43
  have test43 : (QEvent.status (opening g)) ≠ 0#64 := by simp [QReset.status,QEvent.status,cond]
  erw [if_pos test43] at br43
  let m49 := redirect c.base 43 49 m43
  obtain ⟨h43,l49⟩ := l43.taken (j:=49) e br43
  have r43 : Recorded c (event c.base 43) m43 m49 := h43.recorded rfl
  have ex49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 49 m49) = .ok 0#64 _ from rfl) (put10 _ _)
  let m50 := advanceRegister c.base 49 m49 .x10 (0#64)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x10 (0#64) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have lhs50 : m50.regs.get? .x10 = some ((0#64)) := by
    simp (disch := decide) only [m50,m49,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have br50 := branch50 e l50 lhs50
  dsimp only at br50
  have test50 : (0#64) = 0#64 := by simp
  erw [if_pos test50] at br50
  let m159 := redirect c.base 50 159 m50
  obtain ⟨h50,l159⟩ := l50.taken (j:=159) e br50
  have r50 : Recorded c (event c.base 50) m50 m159 := h50.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.openFull,g⟩) m159 :=
    r43 (r49 (r50 (.done _)))
  have regs : registers c m159 (Edge.dst c.q ⟨.openFull,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m159,m50,m49,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m50,m49,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m50,m49,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m50,m49,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m50,m49,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m50,m49,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m159,⟨m159,seg,rfl⟩,f.same l159.stable rfl,?_,l159.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m159,m50,m49,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl

end Libp2p.QuicEmit.RISCV64
