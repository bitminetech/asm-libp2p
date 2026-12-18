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

theorem step_closeFull (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.closeFull,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l143 : Live c p s t 143 := f.live e pc
  let m143 := t
  have cond : ¬(closing g).enough := ok
  have reply : t.regs.get? .x10 = some (QEvent.status (closing g)) ∧ ((closing g).enough → loadWord p t (c.frame+128) = word (closing g).offset) := ans
  obtain ⟨status,receipt⟩ := reply
  have lhs143 : m143.regs.get? .x10 = some ((QEvent.status (closing g))) := by
    simp (disch := decide) only [m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have br143 := branch143 e l143 lhs143
  dsimp only at br143
  have test143 : (QEvent.status (closing g)) ≠ 0#64 := by simp [QReset.status,QEvent.status,cond]
  erw [if_pos test143] at br143
  let m149 := redirect c.base 143 149 m143
  obtain ⟨h143,l149⟩ := l143.taken (j:=149) e br143
  have r143 : Recorded c (event c.base 143) m143 m149 := h143.recorded rfl
  have ex149 := Observed.RISCV64.execute_addi (prepared c.base 149 m149) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 149 m149) = .ok 0#64 _ from rfl) (put10 _ _)
  let m150 := advanceRegister c.base 149 m149 .x10 (0#64)
  obtain ⟨h149,l150⟩ := l149.writeReg (j:=150) e .x10 (0#64) rfl (by decide) rfl ex149
  have r149 : Recorded c (event c.base 149) m149 m150 := h149.recorded rfl
  have lhs150 : m150.regs.get? .x10 = some ((0#64)) := by
    simp (disch := decide) only [m150,m149,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have br150 := branch150 e l150 lhs150
  dsimp only at br150
  have test150 : (0#64) = 0#64 := by simp
  erw [if_pos test150] at br150
  let m159 := redirect c.base 150 159 m150
  obtain ⟨h150,l159⟩ := l150.taken (j:=159) e br150
  have r150 : Recorded c (event c.base 150) m150 m159 := h150.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.closeFull,g⟩) m159 :=
    r143 (r149 (r150 (.done _)))
  have regs : registers c m159 (Edge.dst c.q ⟨.closeFull,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m159,m150,m149,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m150,m149,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m150,m149,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m150,m149,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m150,m149,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m150,m149,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m159,⟨m159,seg,rfl⟩,f.same l159.stable rfl,?_,l159.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m159,m150,m149,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl

end Libp2p.QuicEmit.RISCV64
