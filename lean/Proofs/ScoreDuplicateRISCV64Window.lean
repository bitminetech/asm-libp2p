import Proofs.ScoreDuplicateRISCV64Check
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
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



theorem inWindow (e : Boundary c p s)
    (l16 : Live c p s t 16) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (arg2 : t.regs.get? .x2 = some (c.frame))
    (arg10 : t.regs.get? .x10 = some (c.state))
    (arg11 : t.regs.get? .x11 = some (c.request))
    (arg13 : t.regs.get? .x13 = some (seenAddr c.state c.q))
    (arg15 : t.regs.get? .x15 = some (word c.q.peer))
    (arg16 : t.regs.get? .x16 = some (word c.q.topic)) :
    ∃ u, Segment c.base c.caller t (windowPath c) u ∧
      Live c p s u (if c.q.window.toNat < (c.q.now - c.q.validated).toNat then 54 else 26) ∧
      Ready s u ∧ u.mem = (spills c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x15 = some (word c.q.peer) ∧
      u.regs.get? .x16 = some (word c.q.topic) := by
  let m16 := t
  have ex16 := Observed.RISCV64.execute_addi (prepared c.base 16 m16) _ (.Regidx 0) (.Regidx 17) 456 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 16 m16) = .ok 0#64 _ from rfl) (put17 _ _)
  let m17 := advanceRegister c.base 16 m16 .x17 (456#64)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x17 (456#64) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have lhs17 : m17.regs.get? .x16 = some (word c.q.topic) := by
    simp (disch := decide) only [m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have rhs17 : m17.regs.get? .x17 = some (456#64) := by
    simp (disch := decide) only [m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have ex17 := ShellSize.RISCV64.execute_multiply (prepared c.base 17 m17) (.Regidx 16) (.Regidx 17) (.Regidx 17) _ _ _
    (reg16 _ _ ((prepare_read (by decide)).trans lhs17)) (reg17 _ _ ((prepare_read (by decide)).trans rhs17)) (put17 _ _)
  let m18 := advanceRegister c.base 17 m17 .x17 (word c.q.topic * 456#64)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x17 (word c.q.topic * 456#64) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have ptr18 : m18.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have ok18 : c.readable (c.state+1344) 8 := by
    have fits : 1344 + 8 ≤ c.q.extent := by have := e.valid.header; omega
    refine ⟨rfl,.inr (.inr ⟨1344,fits,?_⟩)⟩
    rfl
  have read18 : loadWord p m18 (c.state+1344) = word c.q.start := by
    have fits : 1344 + 8 ≤ c.q.extent := by have := e.valid.header; omega
    refine Eq.trans ?_ e.inputs.start
    have addr : c.state+1344 = c.state + word (1344) := by rfl
    rw [addr]
    exact readFixed e _ fits ((spillChange e).same mem)
  let m19 := advanceRegister c.base 18 m18 .x14 (word c.q.start)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=(c.state)) (a:=c.state+1344) (word:=word c.q.start) e
    (.Regidx 10) (.Regidx 14) 1344 .x14 id rfl ok18 (alignRead e ok18) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr18))
    read18 put14 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.state+1344,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x10).map (fun y => (y + (1344#64),8))) = _
    rw [ptr18]; rfl
  have lhs19 : m19.regs.get? .x17 = some (word c.q.topic * 456#64) := by
    simp (disch := decide) only [m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have rhs19 : m19.regs.get? .x14 = some (word c.q.start) := by
    simp (disch := decide) only [m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have ex19 := Observed.RISCV64.execute_add (prepared c.base 19 m19) _ (.Regidx 14) (.Regidx 17) (.Regidx 17) _ _
    (reg17 _ _ ((prepare_read (by decide)).trans lhs19)) (reg14 _ _ ((prepare_read (by decide)).trans rhs19)) (put17 _ _)
  let m20 := advanceRegister c.base 19 m19 .x17 (word c.q.topic * 456#64 + word c.q.start)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x17 (word c.q.topic * 456#64 + word c.q.start) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have lhs20 : m20.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have rhs20 : m20.regs.get? .x17 = some ((word c.q.topic * 456#64 + word c.q.start)) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have ex20 := Observed.RISCV64.execute_add (prepared c.base 20 m20) _ (.Regidx 17) (.Regidx 10) (.Regidx 17) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs20)) (reg17 _ _ ((prepare_read (by decide)).trans rhs20)) (put17 _ _)
  let m21 := advanceRegister c.base 20 m20 .x17 (topicAddr c.state c.q)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x17 (topicAddr c.state c.q) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have ptr21 : m21.regs.get? .x17 = some (topicAddr c.state c.q) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have ok21 : c.readable (topicAddr c.state c.q+416) 8 := by
    have fits : c.q.start + c.q.topic * 456 + 416 + 8 ≤ c.q.extent := by have h := TopicAt.recordFits e.valid.table e.valid.topic; unfold TopicAt.slotOffset TopicAt.topicStride at h; omega
    refine ⟨rfl,.inr (.inr ⟨c.q.start + c.q.topic * 456 + 416,fits,?_⟩)⟩
    rw [topicLocation]; simp only [word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have read21 : loadWord p m21 (topicAddr c.state c.q+416) = c.q.window := by
    have fits : c.q.start + c.q.topic * 456 + 416 + 8 ≤ c.q.extent := by have h := TopicAt.recordFits e.valid.table e.valid.topic; unfold TopicAt.slotOffset TopicAt.topicStride at h; omega
    refine Eq.trans ?_ e.inputs.window
    have addr : topicAddr c.state c.q+416 = c.state + word (c.q.start + c.q.topic * 456 + 416) := by rw [topicLocation]; simp only [word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    rw [addr]
    exact readFixed e _ fits ((spillChange e).same mem)
  let m22 := advanceRegister c.base 21 m21 .x17 (c.q.window)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=(topicAddr c.state c.q)) (a:=topicAddr c.state c.q+416) (word:=c.q.window) e
    (.Regidx 17) (.Regidx 17) 416 .x17 id rfl ok21 (alignRead e ok21) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr21))
    read21 put17 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (topicAddr c.state c.q+416,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x17).map (fun y => (y + (416#64),8))) = _
    rw [ptr21]; rfl
  have ptr22 : m22.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have ok22 : c.readable (c.request+32) 8 := ⟨rfl,.inr (.inl ⟨32,by decide,rfl⟩)⟩
  have read22 : loadWord p m22 (c.request+32) = c.q.now := by
    exact (requestAt e ((spillChange e).widen (fun _ h => .inl h) |>.same mem) 32 (by decide)).trans e.inputs.now
  let m23 := advanceRegister c.base 22 m22 .x14 (c.q.now)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=(c.request)) (a:=c.request+32) (word:=c.q.now) e
    (.Regidx 11) (.Regidx 14) 32 .x14 id rfl ok22 (alignRead e ok22) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr22))
    read22 put14 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.request+32,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [ptr22]; rfl
  have ptr23 : m23.regs.get? .x13 = some (seenAddr c.state c.q) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have ok23 : c.readable (seenAddr c.state c.q+56) 8 := by
    have fits : c.q.seen + 56 + 8 ≤ c.q.extent := by have := e.valid.seenExtent; omega
    refine ⟨rfl,.inr (.inr ⟨c.q.seen + 56,fits,?_⟩)⟩
    simp only [seenAddr,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have read23 : loadWord p m23 (seenAddr c.state c.q+56) = c.q.validated := by
    have fits : c.q.seen + 56 + 8 ≤ c.q.extent := by have := e.valid.seenExtent; omega
    refine Eq.trans ?_ e.inputs.validated
    have addr : seenAddr c.state c.q+56 = c.state + word (c.q.seen + 56) := by simp only [seenAddr,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    rw [addr]
    exact readFixed e _ fits ((spillChange e).same mem)
  let m24 := advanceRegister c.base 23 m23 .x13 (c.q.validated)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=(seenAddr c.state c.q)) (a:=seenAddr c.state c.q+56) (word:=c.q.validated) e
    (.Regidx 13) (.Regidx 13) 56 .x13 id rfl ok23 (alignRead e ok23) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr23))
    read23 put13 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (seenAddr c.state c.q+56,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x13).map (fun y => (y + (56#64),8))) = _
    rw [ptr23]; rfl
  have lhs24 : m24.regs.get? .x14 = some (c.q.now) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have rhs24 : m24.regs.get? .x13 = some (c.q.validated) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have ex24 := Observed.RISCV64.execute_sub (prepared c.base 24 m24) _ (.Regidx 13) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs24)) (reg13 _ _ ((prepare_read (by decide)).trans rhs24)) (put14 _ _)
  let m25 := advanceRegister c.base 24 m24 .x14 (c.q.now - c.q.validated)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x14 (c.q.now - c.q.validated) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have bl : m25.regs.get? .x17 = some (c.q.window) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  have br : m25.regs.get? .x14 = some (c.q.now - c.q.validated) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  let m26 := go c.base 25 54 m25 (c.q.window.toNat < (c.q.now - c.q.validated).toNat)
  obtain ⟨h25,l26⟩ := l25.choose (j:=54) (k:=26) e rfl (c.q.window.toNat < (c.q.now - c.q.validated).toNat) (branch25 e l25 bl br)
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have a17 : Ready s m17 := armed.advance _ _ _ _ rfl
  have a18 : Ready s m18 := a17.advance _ _ _ _ rfl
  have a19 : Ready s m19 := a18.advance _ _ _ _ rfl
  have a20 : Ready s m20 := a19.advance _ _ _ _ rfl
  have a21 : Ready s m21 := a20.advance _ _ _ _ rfl
  have a22 : Ready s m22 := a21.advance _ _ _ _ rfl
  have a23 : Ready s m23 := a22.advance _ _ _ _ rfl
  have a24 : Ready s m24 := a23.advance _ _ _ _ rfl
  have a25 : Ready s m25 := a24.advance _ _ _ _ rfl
  have a26 : Ready s m26 := a25.test _ _ _ _
  refine ⟨m26,r16 (r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (.done _)))))))))),l26,a26,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg15,arg16,BitVec.add_zero]

end Libp2p.ScoreDuplicate.RISCV64
