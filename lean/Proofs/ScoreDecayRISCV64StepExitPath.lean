import Proofs.ScoreDecayRISCV64Carry
noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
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
variable {v w : Store} {m n : Machine}


theorem stepExit (e : Boundary c p s) : Progress c p s .exit := by
  intro ok t w initial
  obtain ⟨f,pc,sp,cur⟩ := initial
  obtain ⟨_,_,k19,_⟩ := cur
  let m14 := t
  have l14 : Live c p s t 14 := f.live e pc
  have test14 : m14.regs.get? .x19 = some (word (c.q.peerCount - c.q.peerCount)) := by
    simp (disch := decide) only [m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  have br14 := branch14 e l14 test14
  dsimp only at br14
  erw [if_pos (show word (c.q.peerCount - c.q.peerCount) = 0#64 by simp [word])] at br14
  let m60 := redirect c.base 14 60 m14
  obtain ⟨h14,l60⟩ := l14.taken (j:=60) e br14
  have r14 : Recorded c (event c.base 14) m14 m60 := h14.recorded rfl
  have ex60 := Observed.RISCV64.execute_addi (prepared c.base 60 m60) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 60 m60) = .ok 0#64 _ from rfl) (put10 _ _)
  let m61 := advanceRegister c.base 60 m60 .x10 (0#64)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x10 (0#64) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have ptr61 : m61.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  have ok61 : c.readable (c.frame+48) 8 := ⟨rfl,.inl ⟨48,by decide,by decide,rfl⟩⟩
  have read61 : loadWord p m61 (c.frame+48) = loadWord p t (c.frame+48) := by
    rfl
  let m62 := advanceRegister c.base 61 m61 .x22 (loadWord p t (c.frame+48))
  obtain ⟨h61,l62⟩ := l61.load (j:=62) (ptr:=c.frame) (a:=c.frame+48) (word:=loadWord p t (c.frame+48)) e
    (.Regidx 2) (.Regidx 22) 48 .x22 id rfl ok61 (alignRead e ok61) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr61))
    read61 put22 rfl (by decide) rfl
  have r61 : Recorded c (event c.base 61 (some (c.frame+48,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr61]; rfl
  have ptr62 : m62.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  have ok62 : c.readable (c.frame+40) 8 := ⟨rfl,.inl ⟨40,by decide,by decide,rfl⟩⟩
  have read62 : loadWord p m62 (c.frame+40) = loadWord p t (c.frame+40) := by
    rfl
  let m63 := advanceRegister c.base 62 m62 .x21 (loadWord p t (c.frame+40))
  obtain ⟨h62,l63⟩ := l62.load (j:=63) (ptr:=c.frame) (a:=c.frame+40) (word:=loadWord p t (c.frame+40)) e
    (.Regidx 2) (.Regidx 21) 40 .x21 id rfl ok62 (alignRead e ok62) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr62))
    read62 put21 rfl (by decide) rfl
  have r62 : Recorded c (event c.base 62 (some (c.frame+40,8))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr62]; rfl
  have ptr63 : m63.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  have ok63 : c.readable (c.frame+32) 8 := ⟨rfl,.inl ⟨32,by decide,by decide,rfl⟩⟩
  have read63 : loadWord p m63 (c.frame+32) = loadWord p t (c.frame+32) := by
    rfl
  let m64 := advanceRegister c.base 63 m63 .x20 (loadWord p t (c.frame+32))
  obtain ⟨h63,l64⟩ := l63.load (j:=64) (ptr:=c.frame) (a:=c.frame+32) (word:=loadWord p t (c.frame+32)) e
    (.Regidx 2) (.Regidx 20) 32 .x20 id rfl ok63 (alignRead e ok63) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr63))
    read63 put20 rfl (by decide) rfl
  have r63 : Recorded c (event c.base 63 (some (c.frame+32,8))) m63 m64 := by
    apply h63.recorded
    change event c.base 63 ((m63.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr63]; rfl
  have ptr64 : m64.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  have ok64 : c.readable (c.frame+24) 8 := ⟨rfl,.inl ⟨24,by decide,by decide,rfl⟩⟩
  have read64 : loadWord p m64 (c.frame+24) = loadWord p t (c.frame+24) := by
    rfl
  let m65 := advanceRegister c.base 64 m64 .x19 (loadWord p t (c.frame+24))
  obtain ⟨h64,l65⟩ := l64.load (j:=65) (ptr:=c.frame) (a:=c.frame+24) (word:=loadWord p t (c.frame+24)) e
    (.Regidx 2) (.Regidx 19) 24 .x19 id rfl ok64 (alignRead e ok64) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr64))
    read64 put19 rfl (by decide) rfl
  have r64 : Recorded c (event c.base 64 (some (c.frame+24,8))) m64 m65 := by
    apply h64.recorded
    change event c.base 64 ((m64.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr64]; rfl
  have ptr65 : m65.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  have ok65 : c.readable (c.frame+16) 8 := ⟨rfl,.inl ⟨16,by decide,by decide,rfl⟩⟩
  have read65 : loadWord p m65 (c.frame+16) = loadWord p t (c.frame+16) := by
    rfl
  let m66 := advanceRegister c.base 65 m65 .x18 (loadWord p t (c.frame+16))
  obtain ⟨h65,l66⟩ := l65.load (j:=66) (ptr:=c.frame) (a:=c.frame+16) (word:=loadWord p t (c.frame+16)) e
    (.Regidx 2) (.Regidx 18) 16 .x18 id rfl ok65 (alignRead e ok65) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr65))
    read65 put18 rfl (by decide) rfl
  have r65 : Recorded c (event c.base 65 (some (c.frame+16,8))) m65 m66 := by
    apply h65.recorded
    change event c.base 65 ((m65.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr65]; rfl
  have ptr66 : m66.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  have ok66 : c.readable (c.frame+8) 8 := ⟨rfl,.inl ⟨8,by decide,by decide,rfl⟩⟩
  have read66 : loadWord p m66 (c.frame+8) = loadWord p t (c.frame+8) := by
    rfl
  let m67 := advanceRegister c.base 66 m66 .x9 (loadWord p t (c.frame+8))
  obtain ⟨h66,l67⟩ := l66.load (j:=67) (ptr:=c.frame) (a:=c.frame+8) (word:=loadWord p t (c.frame+8)) e
    (.Regidx 2) (.Regidx 9) 8 .x9 id rfl ok66 (alignRead e ok66) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr66))
    read66 put9 rfl (by decide) rfl
  have r66 : Recorded c (event c.base 66 (some (c.frame+8,8))) m66 m67 := by
    apply h66.recorded
    change event c.base 66 ((m66.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr66]; rfl
  have ptr67 : m67.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m67,m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  have ok67 : c.readable (c.frame) 8 := ⟨rfl,.inl ⟨0,by decide,by decide,by simp [word]⟩⟩
  have read67 : loadWord p m67 (c.frame) = c.caller := by
    exact Option.some.inj (f.stack.x1.symm.trans e.returnPtr)
  let m68 := advanceRegister c.base 67 m67 .x1 (c.caller)
  obtain ⟨h67,l68⟩ := l67.load (j:=68) (ptr:=c.frame) (a:=c.frame) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ok67 (alignRead e ok67) (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr67))
    read67 write_x1 rfl (by decide) rfl
  have r67 : Recorded c (event c.base 67 (some (c.frame,8))) m67 m68 := by
    apply h67.recorded
    change event c.base 67 ((m67.regs.get? .x2).map (fun y => (y + (0#64),8))) = _
    rw [ptr67]; simp
  have stack : m68.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m68,m67,m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  have effect := execute_stack_adjust (prepared c.base 68 m68) c.frame 64#12
    (by rw [prepare_read (by decide)]; exact stack)
  have pop : c.frame + (64#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect
  let m69 := advanceRegister c.base 68 m68 .x2 c.stack
  obtain ⟨h68,l69⟩ := l68.writeReg (j := 69) e .x2 c.stack rfl (by decide) rfl effect
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have ra : m69.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  have prep : Stable p s (prepared c.base 69 m69) := l69.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 69 m69) c.caller (sequentialTarget c.base 69)
    (by rw [prepare_read (by decide)]; exact ra) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let post := returns c.base c.caller m69
  have r69 : Recorded c (event c.base 69) m69 post :=
    InstructionEdge.recorded (l69.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      post.regs.get? r = m69.regs.get? r := by
    rw [show post = returns c.base c.caller m69 from rfl,returns,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ next,prepare_read next]
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.q .exit) post :=
    r14 (r60 (r61 (r62 (r63 (r64 (r65 (r66 (r67 (r68 (r69 (.done _)))))))))))
  refine ⟨post,⟨post,seg,rfl⟩,?_,⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,
    (kept .x1 (by decide) (by decide)).trans ra,?_⟩,f.delta.same rfl,?_⟩
  · rw [kept _ (by decide) (by decide)]
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  · rw [kept _ (by decide) (by decide)]
    simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
  · intro r h
    unfold saved at h
    split at h
    · rw [kept _ (by decide) (by decide),f.stack.x9]
      simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x18]
      simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x19]
      simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x20]
      simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x21]
      simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x22]
      simp (disch := decide) only [m69,m68,m67,m66,m65,m64,m63,m62,m61,m60,m14,advance_other,advance_known,store_other,proceeded,redirected,enterD32_other,enterD36_other,enterD40_other,enterD44_other,enterD52_other,sp,k19,BitVec.add_zero] <;> rfl
    · contradiction
  · unfold view; rw [sameRead p (show post.mem = t.mem from rfl)]; exact f.snap

end Libp2p.ScoreDecay.RISCV64
