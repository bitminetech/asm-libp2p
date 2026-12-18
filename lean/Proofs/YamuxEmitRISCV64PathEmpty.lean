import Proofs.GSRpcRISCV64Shifts
import Proofs.YamuxEmitRISCV64Words
import Proofs.YamuxEmitRISCV64Branch
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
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


open SeenFind (AtByte)
open IdxFind.RISCV64 (reg28 put28)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_empty (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.empty,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l189 : Live c p s t 189 := f.live e pc
  let m189 := t
  have cond : g.queue = [] := ok
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path True.intro agree
  have ptr189 : m189.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ok189 : c.readable ((c.buffers.stream c.q)+88) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 88 (by decide) (by decide),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read189 : loadWord p m189 ((c.buffers.stream c.q)+88) = g.head := by
    rw [sameRead p (show m189.mem = t.mem from rfl)]
    exact md.head
  let m190 := advanceRegister c.base 189 m189 .x5 (g.head)
  obtain ⟨h189,l190⟩ := l189.load (j:=190) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+88) (word:=g.head) e
    (.Regidx 18) (.Regidx 5) 88 .x5 id rfl ok189 (alignRead e ok189) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr189))
    read189 put5 rfl (by decide) rfl
  have r189 : Recorded c (event c.base 189 (some ((c.buffers.stream c.q)+88,8))) m189 m190 := by
    apply h189.recorded
    change event c.base 189 ((m189.regs.get? .x18).map (fun y => (y + (88#64),8))) = _
    rw [ptr189]; rfl
  have ex190 := Observed.RISCV64.execute_addi (prepared c.base 190 m190) _ (.Regidx 0) (.Regidx 6) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 190 m190) = .ok 0#64 _ from rfl) (put6 _ _)
  let m191 := advanceRegister c.base 190 m190 .x6 (18446744073709551615#64)
  obtain ⟨h190,l191⟩ := l190.writeReg (j:=191) e .x6 (18446744073709551615#64) rfl (by decide) rfl ex190
  have r190 : Recorded c (event c.base 190) m190 m191 := h190.recorded rfl
  have lhs191 : m191.regs.get? .x5 = some ((g.head)) := by
    simp (disch := decide) only [m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs191 : m191.regs.get? .x6 = some ((18446744073709551615#64)) := by
    simp (disch := decide) only [m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br191 := branch191 e l191 lhs191 rhs191
  dsimp only at br191
  have test191 : (g.head) = (18446744073709551615#64) := by simp [Cursor.head,cond]
  erw [if_pos test191] at br191
  let m263 := redirect c.base 191 263 m191
  obtain ⟨h191,l263⟩ := l191.taken (j:=263) e br191
  have r191 : Recorded c (event c.base 191) m191 m263 := h191.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.empty,g⟩) m263 :=
    r189 (r190 (r191 (.done _)))
  have regs : registers c m263 (Edge.dst c.q ⟨.empty,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m263,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m263,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m263,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m263,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m263,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m263,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m263,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m263,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m263,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m263,⟨m263,seg,rfl⟩,f.same l263.stable rfl,?_,l263.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m263,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
