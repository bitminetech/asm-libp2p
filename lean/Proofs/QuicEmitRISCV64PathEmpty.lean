import Proofs.GSRpcRISCV64Shifts
import Proofs.QuicEmitRISCV64Words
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

theorem step_empty (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.empty,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l63 : Live c p s t 63 := f.live e pc
  let m63 := t
  have cond : g.queue = [] := ok
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path (by exact True.intro) agree
  have ptr63 : m63.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ok63 : c.readable ((c.buffers.stream c.q)+88) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(streamField c.q 88 (by decide) (by decide)),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read63 : loadWord p m63 ((c.buffers.stream c.q)+88) = g.head := by
    rw [sameRead p (show m63.mem = t.mem from rfl)]
    exact md.head
  let m64 := advanceRegister c.base 63 m63 .x5 (g.head)
  obtain ⟨h63,l64⟩ := l63.load (j:=64) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+88) (word:=g.head) e
    (.Regidx 18) (.Regidx 5) 88 .x5 id rfl ok63 (alignRead e ok63) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr63))
    read63 put5 rfl (by decide) rfl
  have r63 : Recorded c (event c.base 63 (some ((c.buffers.stream c.q)+88,8))) m63 m64 := by
    apply h63.recorded
    change event c.base 63 ((m63.regs.get? .x18).map (fun y => (y + (88#64),8))) = _
    rw [ptr63]; rfl
  have ex64 := Observed.RISCV64.execute_addi (prepared c.base 64 m64) _ (.Regidx 0) (.Regidx 6) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 64 m64) = .ok 0#64 _ from rfl) (put6 _ _)
  let m65 := advanceRegister c.base 64 m64 .x6 (18446744073709551615#64)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x6 (18446744073709551615#64) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  have lhs65 : m65.regs.get? .x5 = some ((g.head)) := by
    simp (disch := decide) only [m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs65 : m65.regs.get? .x6 = some ((18446744073709551615#64)) := by
    simp (disch := decide) only [m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br65 := branch65 e l65 lhs65 rhs65
  dsimp only at br65
  have test65 : (g.head) = (18446744073709551615#64) := by simp [Cursor.head,cond]
  erw [if_pos test65] at br65
  let m130 := redirect c.base 65 130 m65
  obtain ⟨h65,l130⟩ := l65.taken (j:=130) e br65
  have r65 : Recorded c (event c.base 65) m65 m130 := h65.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.empty,g⟩) m130 :=
    r63 (r64 (r65 (.done _)))
  have regs : registers c m130 (Edge.dst c.q ⟨.empty,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m130,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m130,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m130,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m130,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m130,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m130,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m130,⟨m130,seg,rfl⟩,f.same l130.stable rfl,?_,l130.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m130,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl

end Libp2p.QuicEmit.RISCV64
