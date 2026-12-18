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

theorem step_stalled (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress c p s ⟨.stalled h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l63 : Live c p s t 63 := f.live e pc
  let m63 := t
  have queue : g.queue = h::xs := ok.1
  have cond : c.q.window ≤ g.flight := ok.2
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path (by exact True.intro) agree
  obtain ⟨headEq,headNe,head8,head16⟩ := headFacts valid queue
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
  have test65 : ¬((g.head) = (18446744073709551615#64)) := by rw [headEq]; exact headNe
  erw [if_neg test65] at br65
  let m66 := proceed c.base 65 m65
  obtain ⟨h65,l66⟩ := l65.fall (j:=66) e rfl br65
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  have ptr66 : m66.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ok66 : c.readable (c.state+1288) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(stateField c.q 1288 (by decide) (by decide)),rfl⟩))⟩
  have read66 : loadWord p m66 (c.state+1288) = c.q.window := by
    rw [sameRead p (show m66.mem = t.mem from rfl)]
    exact md.window
  let m67 := advanceRegister c.base 66 m66 .x6 (c.q.window)
  obtain ⟨h66,l67⟩ := l66.load (j:=67) (ptr:=c.state) (a:=c.state+1288) (word:=c.q.window) e
    (.Regidx 25) (.Regidx 6) 1288 .x6 id rfl ok66 (alignRead e ok66) rfl
    (reg25 _ _ ((prepare_read (by decide)).trans ptr66))
    read66 put6 rfl (by decide) rfl
  have r66 : Recorded c (event c.base 66 (some (c.state+1288,8))) m66 m67 := by
    apply h66.recorded
    change event c.base 66 ((m66.regs.get? .x25).map (fun y => (y + (1288#64),8))) = _
    rw [ptr66]; rfl
  have ptr67 : m67.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ok67 : c.readable ((c.buffers.stream c.q)+360) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(streamField c.q 360 (by decide) (by decide)),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read67 : loadWord p m67 ((c.buffers.stream c.q)+360) = g.flight := by
    rw [sameRead p (show m67.mem = t.mem from rfl)]
    exact md.flight
  let m68 := advanceRegister c.base 67 m67 .x7 (g.flight)
  obtain ⟨h67,l68⟩ := l67.load (j:=68) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+360) (word:=g.flight) e
    (.Regidx 18) (.Regidx 7) 360 .x7 id rfl ok67 (alignRead e ok67) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr67))
    read67 put7 rfl (by decide) rfl
  have r67 : Recorded c (event c.base 67 (some ((c.buffers.stream c.q)+360,8))) m67 m68 := by
    apply h67.recorded
    change event c.base 67 ((m67.regs.get? .x18).map (fun y => (y + (360#64),8))) = _
    rw [ptr67]; rfl
  have lhs68 : m68.regs.get? .x7 = some ((g.flight)) := by
    simp (disch := decide) only [m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs68 : m68.regs.get? .x6 = some ((c.q.window)) := by
    simp (disch := decide) only [m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br68 := branch68 e l68 lhs68 rhs68
  dsimp only at br68
  have test68 : ((c.q.window)).toNat ≤ ((g.flight)).toNat := cond
  erw [if_pos test68] at br68
  let m157 := redirect c.base 68 157 m68
  obtain ⟨h68,l157⟩ := l68.taken (j:=157) e br68
  have r68 : Recorded c (event c.base 68) m68 m157 := h68.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.stalled h xs,g⟩) m157 :=
    r63 (r64 (r65 (r66 (r67 (r68 (.done _))))))
  have regs : registers c m157 (Edge.dst c.q ⟨.stalled h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m157,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m157,⟨m157,seg,rfl⟩,f.same l157.stable rfl,?_,l157.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m157,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl

end Libp2p.QuicEmit.RISCV64
