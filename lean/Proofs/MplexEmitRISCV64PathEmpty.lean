import Proofs.GSRpcRISCV64Shifts
import Proofs.MplexEmitRISCV64Words
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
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
  obtain ⟨k9,k18,k19,k20,k21,k22,k25,k26,ext⟩ := cur
  have l53 : Live c p s t 53 := f.live e pc
  change t.regs.get? .x19 = some (c.buffers.pos c.q g) at k19
  let m53 := t
  have cond : g.queue = [] := ok
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path True.intro agree
  have ptr53 : m53.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ok53 : c.readable ((c.buffers.stream c.q)+88) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 88 (by decide) (by decide),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read53 : loadWord p m53 ((c.buffers.stream c.q)+88) = g.head := by
    rw [sameRead p (show m53.mem = t.mem from rfl)]
    exact md.head
  let m54 := advanceRegister c.base 53 m53 .x5 (g.head)
  obtain ⟨h53,l54⟩ := l53.load (j:=54) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+88) (word:=g.head) e
    (.Regidx 18) (.Regidx 5) 88 .x5 id rfl ok53 (alignRead e ok53) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr53))
    read53 put5 rfl (by decide) rfl
  have r53 : Recorded c (event c.base 53 (some ((c.buffers.stream c.q)+88,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x18).map (fun y => (y + (88#64),8))) = _
    rw [ptr53]; rfl
  have ex54 := Observed.RISCV64.execute_addi (prepared c.base 54 m54) _ (.Regidx 0) (.Regidx 6) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 54 m54) = .ok 0#64 _ from rfl) (put6 _ _)
  let m55 := advanceRegister c.base 54 m54 .x6 (18446744073709551615#64)
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x6 (18446744073709551615#64) rfl (by decide) rfl ex54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  have lhs55 : m55.regs.get? .x5 = some ((g.head)) := by
    simp (disch := decide) only [m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have rhs55 : m55.regs.get? .x6 = some ((18446744073709551615#64)) := by
    simp (disch := decide) only [m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have br55 := branch55 e l55 lhs55 rhs55
  dsimp only at br55
  have test55 : (g.head) = (18446744073709551615#64) := by simp [Cursor.head,cond]
  erw [if_pos test55] at br55
  let m69 := redirect c.base 55 69 m55
  obtain ⟨h55,l69⟩ := l55.taken (j:=69) e br55
  have r55 : Recorded c (event c.base 55) m55 m69 := h55.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.empty,g⟩) m69 :=
    r53 (r54 (r55 (.done _)))
  have regs : registers c m69 (Edge.dst c.q ⟨.empty,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m69,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m69,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m69,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m69,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m69,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m69,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m69,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m69,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
  refine ⟨m69,⟨m69,seg,rfl⟩,f.same l69.stable rfl,?_,l69.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m69,m55,m54,m53,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl

end Libp2p.MplexEmit.RISCV64
