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

theorem step_both (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.both,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l153 : Live c p s t 153 := f.live e pc
  let m153 := t
  have cond : g.flags &&& 80 = 80 := ok
  have src153 : m153.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m153,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex153 := ShellSize.RISCV64.execute_andi (prepared c.base 153 m153) _ (.Regidx 21) (.Regidx 5) 80 _
    (reg21 _ _ ((prepare_read (by decide)).trans src153)) (put5 _ _)
  let m154 := advanceRegister c.base 153 m153 .x5 (g.flags &&& 80#64)
  obtain ⟨h153,l154⟩ := l153.writeReg (j:=154) e .x5 (g.flags &&& 80#64) rfl (by decide) rfl ex153
  have r153 : Recorded c (event c.base 153) m153 m154 := h153.recorded rfl
  have ex154 := Observed.RISCV64.execute_addi (prepared c.base 154 m154) _ (.Regidx 0) (.Regidx 6) 80 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 154 m154) = .ok 0#64 _ from rfl) (put6 _ _)
  let m155 := advanceRegister c.base 154 m154 .x6 (80#64)
  obtain ⟨h154,l155⟩ := l154.writeReg (j:=155) e .x6 (80#64) rfl (by decide) rfl ex154
  have r154 : Recorded c (event c.base 154) m154 m155 := h154.recorded rfl
  have lhs155 : m155.regs.get? .x5 = some ((g.flags &&& 80#64)) := by
    simp (disch := decide) only [m155,m154,m153,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs155 : m155.regs.get? .x6 = some ((80#64)) := by
    simp (disch := decide) only [m155,m154,m153,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br155 := branch155 e l155 lhs155 rhs155
  dsimp only at br155
  have test155 : ¬((g.flags &&& 80#64) ≠ (80#64)) := by simpa [bit,needsClose,QReset.status,QEvent.status] using cond
  erw [if_neg test155] at br155
  let m156 := proceed c.base 155 m155
  obtain ⟨h155,l156⟩ := l155.fall (j:=156) e rfl br155
  have r155 : Recorded c (event c.base 155) m155 m156 := h155.recorded rfl
  have src156 : m156.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m156,m155,m154,m153,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex156 := GSRpc.RISCV64.execute_ori (prepared c.base 156 m156) _ (.Regidx 21) (.Regidx 21) 256 _
    (reg21 _ _ ((prepare_read (by decide)).trans src156)) (put21 _ _)
  let m157 := advanceRegister c.base 156 m156 .x21 (g.flags ||| 256#64)
  obtain ⟨h156,l157⟩ := l156.writeReg (j:=157) e .x21 (g.flags ||| 256#64) rfl (by decide) rfl ex156
  have r156 : Recorded c (event c.base 156) m156 m157 := h156.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.both,g⟩) m157 :=
    r153 (r154 (r155 (r156 (.done _))))
  have regs : registers c m157 (Edge.dst c.q ⟨.both,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m157,m156,m155,m154,m153,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m156,m155,m154,m153,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m157,⟨m157,seg,rfl⟩,f.same l157.stable rfl,?_,l157.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m157,m156,m155,m154,m153,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl

end Libp2p.QuicEmit.RISCV64
