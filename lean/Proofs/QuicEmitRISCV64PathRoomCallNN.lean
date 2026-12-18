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

private theorem removeState (a b : Word) : a + b - a = b := by bv_omega

theorem step_roomCallNN (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) (limit75 : ¬(c.q.window - g.flight ≤ h.length - h.sent)) (limit78 : ¬(least (c.q.window - g.flight) (h.length - h.sent) ≤ 16384)) :
    Progress c p s ⟨.roomCall h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l63 : Live c p s t 63 := f.live e pc
  let m63 := t
  have queue : g.queue = h::xs := ok.1
  have cond : ¬c.q.window ≤ g.flight := ok.2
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
  have test68 : ¬(((c.q.window)).toNat ≤ ((g.flight)).toNat) := cond
  erw [if_neg test68] at br68
  let m69 := proceed c.base 68 m68
  obtain ⟨h68,l69⟩ := l68.fall (j:=69) e rfl br68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have lhs69 : m69.regs.get? .x6 = some ((c.q.window)) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs69 : m69.regs.get? .x7 = some ((g.flight)) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex69 := Observed.RISCV64.execute_sub (prepared c.base 69 m69) _ (.Regidx 7) (.Regidx 6) (.Regidx 23) _ _
    (reg6 _ _ ((prepare_read (by decide)).trans lhs69)) (reg7 _ _ ((prepare_read (by decide)).trans rhs69)) (put23 _ _)
  let m70 := advanceRegister c.base 69 m69 .x23 ((c.q.window) - (g.flight))
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x23 ((c.q.window) - (g.flight)) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have src70 : m70.regs.get? .x5 = some ((g.head)) := by
    simp (disch := decide) only [m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex70 := Observed.RISCV64.execute_addi (prepared c.base 70 m70) _ (.Regidx 5) (.Regidx 5) 4080 _
    (reg5 _ _ ((prepare_read (by decide)).trans src70)) (put5 _ _)
  let m71 := advanceRegister c.base 70 m70 .x5 ((g.head) + 18446744073709551600#64)
  obtain ⟨h70,l71⟩ := l70.writeReg (j:=71) e .x5 ((g.head) + 18446744073709551600#64) rfl (by decide) rfl ex70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  have lhs71 : m71.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs71 : m71.regs.get? .x5 = some (((g.head) + 18446744073709551600#64)) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex71 := Observed.RISCV64.execute_add (prepared c.base 71 m71) _ (.Regidx 5) (.Regidx 25) (.Regidx 5) _ _
    (reg25 _ _ ((prepare_read (by decide)).trans lhs71)) (reg5 _ _ ((prepare_read (by decide)).trans rhs71)) (put5 _ _)
  let m72 := advanceRegister c.base 71 m71 .x5 (c.state + ((g.head) + 18446744073709551600#64))
  obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x5 (c.state + ((g.head) + 18446744073709551600#64)) rfl (by decide) rfl ex71
  have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
  have ptr72 : m72.regs.get? .x5 = some ((c.state+g.head-16)) := by
    simp (disch := decide) only [m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,BitVec.sub_eq_add_neg,BitVec.add_assoc] <;> rfl
  have ok72 : c.readable ((c.state+g.head-16)+24) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,head8,by simp [word,BitVec.ofNat_add,headEq,BitVec.sub_eq_add_neg,BitVec.add_assoc]⟩))⟩
  have read72 : loadWord p m72 ((c.state+g.head-16)+24) = h.length := by
    rw [sameRead p (show m72.mem = t.mem from rfl)]
    simpa [headEq,BitVec.sub_eq_add_neg,BitVec.add_assoc] using md.length h xs queue
  let m73 := advanceRegister c.base 72 m72 .x6 (h.length)
  obtain ⟨h72,l73⟩ := l72.load (j:=73) (ptr:=(c.state+g.head-16)) (a:=(c.state+g.head-16)+24) (word:=h.length) e
    (.Regidx 5) (.Regidx 6) 24 .x6 id rfl ok72 (alignRead e ok72) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr72))
    read72 put6 rfl (by decide) rfl
  have r72 : Recorded c (event c.base 72 (some ((c.state+g.head-16)+24,8))) m72 m73 := by
    apply h72.recorded
    change event c.base 72 ((m72.regs.get? .x5).map (fun y => (y + (24#64),8))) = _
    rw [ptr72]; rfl
  have ptr73 : m73.regs.get? .x5 = some ((c.state+g.head-16)) := by
    simp (disch := decide) only [m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,BitVec.sub_eq_add_neg,BitVec.add_assoc] <;> rfl
  have ok73 : c.readable ((c.state+g.head-16)+32) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,head16,by simp [word,BitVec.ofNat_add,headEq,BitVec.sub_eq_add_neg,BitVec.add_assoc]⟩))⟩
  have read73 : loadWord p m73 ((c.state+g.head-16)+32) = h.sent := by
    rw [sameRead p (show m73.mem = t.mem from rfl)]
    simpa [headEq,BitVec.sub_eq_add_neg,BitVec.add_assoc] using md.sent h xs queue
  let m74 := advanceRegister c.base 73 m73 .x7 (h.sent)
  obtain ⟨h73,l74⟩ := l73.load (j:=74) (ptr:=(c.state+g.head-16)) (a:=(c.state+g.head-16)+32) (word:=h.sent) e
    (.Regidx 5) (.Regidx 7) 32 .x7 id rfl ok73 (alignRead e ok73) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr73))
    read73 put7 rfl (by decide) rfl
  have r73 : Recorded c (event c.base 73 (some ((c.state+g.head-16)+32,8))) m73 m74 := by
    apply h73.recorded
    change event c.base 73 ((m73.regs.get? .x5).map (fun y => (y + (32#64),8))) = _
    rw [ptr73]; rfl
  have lhs74 : m74.regs.get? .x6 = some ((h.length)) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs74 : m74.regs.get? .x7 = some ((h.sent)) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex74 := Observed.RISCV64.execute_sub (prepared c.base 74 m74) _ (.Regidx 7) (.Regidx 6) (.Regidx 6) _ _
    (reg6 _ _ ((prepare_read (by decide)).trans lhs74)) (reg7 _ _ ((prepare_read (by decide)).trans rhs74)) (put6 _ _)
  let m75 := advanceRegister c.base 74 m74 .x6 ((h.length) - (h.sent))
  obtain ⟨h74,l75⟩ := l74.writeReg (j:=75) e .x6 ((h.length) - (h.sent)) rfl (by decide) rfl ex74
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  have lhs75 : m75.regs.get? .x6 = some (((h.length) - (h.sent))) := by
    simp (disch := decide) only [m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs75 : m75.regs.get? .x23 = some (((c.q.window) - (g.flight))) := by
    simp (disch := decide) only [m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br75 := branch75 e l75 lhs75 rhs75
  dsimp only at br75
  have test75 : ¬((((c.q.window) - (g.flight))).toNat ≤ (((h.length) - (h.sent))).toNat) := limit75
  erw [if_neg test75] at br75
  let m76 := proceed c.base 75 m75
  obtain ⟨h75,l76⟩ := l75.fall (j:=76) e rfl br75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  have src76 : m76.regs.get? .x6 = some (((h.length) - (h.sent))) := by
    simp (disch := decide) only [m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex76 := Observed.RISCV64.execute_addi (prepared c.base 76 m76) _ (.Regidx 6) (.Regidx 23) 0 _
    (reg6 _ _ ((prepare_read (by decide)).trans src76)) (put23 _ _)
  let m77 := advanceRegister c.base 76 m76 .x23 (((h.length) - (h.sent)) + 0#64)
  obtain ⟨h76,l77⟩ := l76.writeReg (j:=77) e .x23 (((h.length) - (h.sent)) + 0#64) rfl (by decide) rfl ex76
  have r76 : Recorded c (event c.base 76) m76 m77 := h76.recorded rfl
  have ex77 := ShellSize.RISCV64.execute_lui (prepared c.base 77 m77) (.Regidx 6) 4 _ (put6 _ _)
  let m78 := advanceRegister c.base 77 m77 .x6 (16384#64)
  obtain ⟨h77,l78⟩ := l77.writeReg (j:=78) e .x6 (16384#64) rfl (by decide) rfl ex77
  have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
  have lhs78 : m78.regs.get? .x6 = some ((16384#64)) := by
    simp (disch := decide) only [m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs78 : m78.regs.get? .x23 = some ((((h.length) - (h.sent)) + 0#64)) := by
    simp (disch := decide) only [m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br78 := branch78 e l78 lhs78 rhs78
  dsimp only at br78
  have test78 : ¬(((((h.length) - (h.sent)) + 0#64)).toNat ≤ ((16384#64)).toNat) := by simpa only [least,limit75,if_false,if_true,BitVec.add_zero] using limit78
  erw [if_neg test78] at br78
  let m79 := proceed c.base 78 m78
  obtain ⟨h78,l79⟩ := l78.fall (j:=79) e rfl br78
  have r78 : Recorded c (event c.base 78) m78 m79 := h78.recorded rfl
  have src79 : m79.regs.get? .x6 = some ((16384#64)) := by
    simp (disch := decide) only [m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex79 := Observed.RISCV64.execute_addi (prepared c.base 79 m79) _ (.Regidx 6) (.Regidx 23) 0 _
    (reg6 _ _ ((prepare_read (by decide)).trans src79)) (put23 _ _)
  let m80 := advanceRegister c.base 79 m79 .x23 ((16384#64) + 0#64)
  obtain ⟨h79,l80⟩ := l79.writeReg (j:=80) e .x23 ((16384#64) + 0#64) rfl (by decide) rfl ex79
  have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl
  have ptr80 : m80.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ok80 : c.readable (c.state+1504) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(stateField c.q 1504 (by decide) (by decide)),rfl⟩))⟩
  have read80 : loadWord p m80 (c.state+1504) = word c.q.events := by
    rw [sameRead p (show m80.mem = t.mem from rfl)]
    exact md.offset
  let m81 := advanceRegister c.base 80 m80 .x10 (word c.q.events)
  obtain ⟨h80,l81⟩ := l80.load (j:=81) (ptr:=c.state) (a:=c.state+1504) (word:=word c.q.events) e
    (.Regidx 25) (.Regidx 10) 1504 .x10 id rfl ok80 (alignRead e ok80) rfl
    (reg25 _ _ ((prepare_read (by decide)).trans ptr80))
    read80 put10 rfl (by decide) rfl
  have r80 : Recorded c (event c.base 80 (some (c.state+1504,8))) m80 m81 := by
    apply h80.recorded
    change event c.base 80 ((m80.regs.get? .x25).map (fun y => (y + (1504#64),8))) = _
    rw [ptr80]; rfl
  have lhs81 : m81.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs81 : m81.regs.get? .x10 = some ((word c.q.events)) := by
    simp (disch := decide) only [m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex81 := Observed.RISCV64.execute_add (prepared c.base 81 m81) _ (.Regidx 10) (.Regidx 25) (.Regidx 10) _ _
    (reg25 _ _ ((prepare_read (by decide)).trans lhs81)) (reg10 _ _ ((prepare_read (by decide)).trans rhs81)) (put10 _ _)
  let m82 := advanceRegister c.base 81 m81 .x10 (c.state + (word c.q.events))
  obtain ⟨h81,l82⟩ := l81.writeReg (j:=82) e .x10 (c.state + (word c.q.events)) rfl (by decide) rfl ex81
  have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
  have src82 : m82.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex82 := Observed.RISCV64.execute_addi (prepared c.base 82 m82) _ (.Regidx 2) (.Regidx 11) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src82)) (put11 _ _)
  let m83 := advanceRegister c.base 82 m82 .x11 (c.frame + 112#64)
  obtain ⟨h82,l83⟩ := l82.writeReg (j:=83) e .x11 (c.frame + 112#64) rfl (by decide) rfl ex82
  have r82 : Recorded c (event c.base 82) m82 m83 := h82.recorded rfl
  let m84 := enterD83 c.base m83
  obtain ⟨h83,st⟩ := transferD83 e l83
  have r83 : Recorded c (event c.base 83) m83 m84 := h83.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.roomCall h xs,g⟩) m84 := by
    simp only [traceAt,code,limit75,limit78,if_true,if_false,List.nil_append,List.cons_append,List.map_cons,List.map_nil]
    exact
    r63 (r64 (r65 (r66 (r67 (r68 (r69 (r70 (r71 (r72 (r73 (r74 (r75 (r76 (r77 (r78 (r79 (r80 (r81 (r82 (r83 (.done _)))))))))))))))))))))
  have limit78b : ¬(h.length - h.sent ≤ 16384) := by simpa only [least,limit75,if_false,if_true,BitVec.add_zero] using limit78
  have regs : registers c m84 (Edge.dst c.q ⟨.roomCall h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD83_other,sp,k9,k18,k20,k21,k22,k25,available,least,if_true,if_false,limit75,limit78,limit78b,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD83_other,sp,k9,k18,k20,k21,k22,k25,available,least,if_true,if_false,limit75,limit78,limit78b,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD83_other,sp,k9,k18,k20,k21,k22,k25,available,least,if_true,if_false,limit75,limit78,limit78b,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD83_other,sp,k9,k18,k20,k21,k22,k25,available,least,if_true,if_false,limit75,limit78,limit78b,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD83_other,sp,k9,k18,k20,k21,k22,k25,available,least,if_true,if_false,limit75,limit78,limit78b,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD83_other,sp,k9,k18,k20,k21,k22,k25,available,least,if_true,if_false,limit75,limit78,limit78b,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD83_other,sp,k9,k18,k20,k21,k22,k25,available,least,if_true,if_false,limit75,limit78,limit78b,Edge.dst,opened,bump,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.roomCall h xs,g⟩ (Job.room g.header)) m84 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD83 c.base m83).regs.get? .x1 = some (c.base+336)
      rw [enterD83,read_put_other _ _ _ _ (by decide),read_put,linkD83]
    · change m84.regs.get? .x2 = some c.frame
      simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD83_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · change m84.regs.get? .x10 = some (c.state+word c.q.events)
      simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD83_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · change m84.regs.get? .x11 = some (c.frame+112)
      simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,m64,m63,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD83_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · intro a ha
      cases ha
  have pack : packed (c.instanceAt ⟨.roomCall h xs,g⟩ (Job.room g.header)) (loadWord p m84) (second (c.instanceAt ⟨.roomCall h xs,g⟩ (Job.room g.header))) := by
    exact True.intro
  have frameOut : Frame c p s m84 := f.more e st ((Delta.refl p c.rest t).same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.roomCall h xs,g⟩) m84 := by
    rw [modelCall c p s rs _ (Job.room g.header) ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.room g.header)) rfl frameOut regs args pack same
  exact ⟨u,⟨m84,seg,call⟩,next⟩

end Libp2p.QuicEmit.RISCV64
