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

theorem step_small (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.small,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l135 : Live c p s t 135 := f.live e pc
  let m135 := t
  have cond : g.pending < 65536 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path True.intro agree
  have ptr135 : m135.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ok135 : c.readable ((c.buffers.stream c.q)+80) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 80 (by decide) (by decide),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read135 : loadWord p m135 ((c.buffers.stream c.q)+80) = g.pending := by
    rw [sameRead p (show m135.mem = t.mem from rfl)]
    exact md.pending
  let m136 := advanceRegister c.base 135 m135 .x5 (g.pending)
  obtain ⟨h135,l136⟩ := l135.load (j:=136) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+80) (word:=g.pending) e
    (.Regidx 18) (.Regidx 5) 80 .x5 id rfl ok135 (alignRead e ok135) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr135))
    read135 put5 rfl (by decide) rfl
  have r135 : Recorded c (event c.base 135 (some ((c.buffers.stream c.q)+80,8))) m135 m136 := by
    apply h135.recorded
    change event c.base 135 ((m135.regs.get? .x18).map (fun y => (y + (80#64),8))) = _
    rw [ptr135]; rfl
  have ex136 := ShellSize.RISCV64.execute_lui (prepared c.base 136 m136) (.Regidx 6) 16 _ (put6 _ _)
  let m137 := advanceRegister c.base 136 m136 .x6 (65536#64)
  obtain ⟨h136,l137⟩ := l136.writeReg (j:=137) e .x6 (65536#64) rfl (by decide) rfl ex136
  have r136 : Recorded c (event c.base 136) m136 m137 := h136.recorded rfl
  have lhs137 : m137.regs.get? .x5 = some ((g.pending)) := by
    simp (disch := decide) only [m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs137 : m137.regs.get? .x6 = some ((65536#64)) := by
    simp (disch := decide) only [m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br137 := branch137 e l137 lhs137 rhs137
  dsimp only at br137
  have test137 : ((g.pending)).toNat < ((65536#64)).toNat := cond
  erw [if_pos test137] at br137
  let m189 := redirect c.base 137 189 m137
  obtain ⟨h137,l189⟩ := l137.taken (j:=189) e br137
  have r137 : Recorded c (event c.base 137) m137 m189 := h137.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.small,g⟩) m189 :=
    r135 (r136 (r137 (.done _)))
  have regs : registers c m189 (Edge.dst c.q ⟨.small,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m189,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m189,⟨m189,seg,rfl⟩,f.same l189.stable rfl,?_,l189.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m189,m137,m136,m135,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
