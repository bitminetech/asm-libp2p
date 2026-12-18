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

theorem step_openedAlready (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.openedAlready,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l32 : Live c p s t 32 := f.live e pc
  let m32 := t
  have cond : ¬bit g.flags 2 := ok
  have src32 : m32.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex32 := ShellSize.RISCV64.execute_andi (prepared c.base 32 m32) _ (.Regidx 21) (.Regidx 5) 2 _
    (reg21 _ _ ((prepare_read (by decide)).trans src32)) (put5 _ _)
  let m33 := advanceRegister c.base 32 m32 .x5 (g.flags &&& 2#64)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x5 (g.flags &&& 2#64) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have lhs33 : m33.regs.get? .x5 = some ((g.flags &&& 2#64)) := by
    simp (disch := decide) only [m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br33 := branch33 e l33 lhs33
  dsimp only at br33
  have test33 : (g.flags &&& 2#64) = 0#64 := by simpa [bit,needsClose,QReset.status,QEvent.status] using cond
  erw [if_pos test33] at br33
  let m62 := redirect c.base 33 62 m33
  obtain ⟨h33,l62⟩ := l33.taken (j:=62) e br33
  have r33 : Recorded c (event c.base 33) m33 m62 := h33.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.openedAlready,g⟩) m62 :=
    r32 (r33 (.done _))
  have regs : registers c m62 (Edge.dst c.q ⟨.openedAlready,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m62,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m62,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m62,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m62,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m62,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m62,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m62,⟨m62,seg,rfl⟩,f.same l62.stable rfl,?_,l62.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m62,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl

end Libp2p.QuicEmit.RISCV64
