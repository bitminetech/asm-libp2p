import Proofs.ScoreDuplicateRISCV64Start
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



theorem readEntry (e : Boundary c p s)
    (l6 : Live c p s t 6) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (arg2 : t.regs.get? .x2 = some (c.frame))
    (arg10 : t.regs.get? .x10 = some (c.state))
    (arg11 : t.regs.get? .x11 = some (c.request))
    (arg13 : t.regs.get? .x13 = some (seenAddr c.state c.q)) :
    ∃ u, Segment c.base c.caller t (readPath c) u ∧
      Live c p s u (if c.q.status = 0#64 then 40 else 10) ∧
      Ready s u ∧ u.mem = (spills c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (seenAddr c.state c.q) ∧
      u.regs.get? .x14 = some (c.q.status) ∧
      u.regs.get? .x15 = some (word c.q.peer) ∧
      u.regs.get? .x16 = some (packed c.q) := by
  let m6 := t
  have ptr6 : m6.regs.get? .x13 = some (seenAddr c.state c.q) := by
    simp (disch := decide) only [m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,BitVec.add_zero]
  have ok6 : c.readable (seenAddr c.state c.q+48) 8 := by
    have fits : c.q.seen + 48 + 8 ≤ c.q.extent := by have := e.valid.seenExtent; omega
    refine ⟨rfl,.inr (.inr ⟨c.q.seen + 48,fits,?_⟩)⟩
    simp only [seenAddr,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have read6 : loadWord p m6 (seenAddr c.state c.q+48) = c.q.status := by
    have fits : c.q.seen + 48 + 8 ≤ c.q.extent := by have := e.valid.seenExtent; omega
    refine Eq.trans ?_ e.inputs.status
    have addr : seenAddr c.state c.q+48 = c.state + word (c.q.seen + 48) := by simp only [seenAddr,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    rw [addr]
    exact readFixed e _ fits ((spillChange e).same mem)
  let m7 := advanceRegister c.base 6 m6 .x14 (c.q.status)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=(seenAddr c.state c.q)) (a:=seenAddr c.state c.q+48) (word:=c.q.status) e
    (.Regidx 13) (.Regidx 14) 48 .x14 id rfl ok6 (alignRead e ok6) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr6))
    read6 put14 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (seenAddr c.state c.q+48,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x13).map (fun y => (y + (48#64),8))) = _
    rw [ptr6]; rfl
  have ptr7 : m7.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,BitVec.add_zero]
  have ok7 : c.readable (c.request) 8 := ⟨rfl,.inr (.inl ⟨0,by decide,(BitVec.add_zero _).symm⟩)⟩
  have read7 : loadWord p m7 (c.request) = word c.q.peer := by
    exact (show loadWord p m7 c.request = loadWord p s c.request by simpa [word] using (requestAt e ((spillChange e).widen (fun _ h => .inl h) |>.same mem) 0 (by decide))).trans e.inputs.peer
  let m8 := advanceRegister c.base 7 m7 .x15 (word c.q.peer)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=(c.request)) (a:=c.request) (word:=word c.q.peer) e
    (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok7 (alignRead e ok7) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr7))
    read7 put15 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.request,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr7]; simp
  have ptr8 : m8.regs.get? .x13 = some (seenAddr c.state c.q) := by
    simp (disch := decide) only [m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,BitVec.add_zero]
  have ok8 : c.readable (seenAddr c.state c.q+64) 8 := by
    have fits : c.q.seen + 64 + 8 ≤ c.q.extent := by have := e.valid.seenExtent; omega
    refine ⟨rfl,.inr (.inr ⟨c.q.seen + 64,fits,?_⟩)⟩
    simp only [seenAddr,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have read8 : loadWord p m8 (seenAddr c.state c.q+64) = packed c.q := by
    have fits : c.q.seen + 64 + 8 ≤ c.q.extent := by have := e.valid.seenExtent; omega
    refine Eq.trans ?_ e.inputs.combined
    have addr : seenAddr c.state c.q+64 = c.state + word (c.q.seen + 64) := by simp only [seenAddr,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    rw [addr]
    exact readFixed e _ fits ((spillChange e).same mem)
  let m9 := advanceRegister c.base 8 m8 .x16 (packed c.q)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=(seenAddr c.state c.q)) (a:=seenAddr c.state c.q+64) (word:=packed c.q) e
    (.Regidx 13) (.Regidx 16) 64 .x16 id rfl ok8 (alignRead e ok8) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr8))
    read8 put16 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (seenAddr c.state c.q+64,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x13).map (fun y => (y + (64#64),8))) = _
    rw [ptr8]; rfl
  have bl : m9.regs.get? .x14 = some (c.q.status) := by
    simp (disch := decide) only [m9,m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,BitVec.add_zero]
  let m10 := go c.base 9 40 m9 (c.q.status = 0#64)
  obtain ⟨h9,l10⟩ := l9.choose (j:=40) (k:=10) e rfl (c.q.status = 0#64) (branch9 e l9 bl)
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have a7 : Ready s m7 := armed.advance _ _ _ _ rfl
  have a8 : Ready s m8 := a7.advance _ _ _ _ rfl
  have a9 : Ready s m9 := a8.advance _ _ _ _ rfl
  have a10 : Ready s m10 := a9.test _ _ _ _
  refine ⟨m10,r6 (r7 (r8 (r9 (.done _)))),l10,a10,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m10,m9,m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,BitVec.add_zero]
  · simp (disch := decide) only [m10,m9,m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,BitVec.add_zero]
  · simp (disch := decide) only [m10,m9,m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,BitVec.add_zero]
  · simp (disch := decide) only [m10,m9,m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,BitVec.add_zero]
  · simp (disch := decide) only [m10,m9,m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,BitVec.add_zero]
  · simp (disch := decide) only [m10,m9,m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,BitVec.add_zero]
  · simp (disch := decide) only [m10,m9,m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,BitVec.add_zero]

theorem checkInvalid (e : Boundary c p s)
    (l10 : Live c p s t 10) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (arg2 : t.regs.get? .x2 = some (c.frame))
    (arg10 : t.regs.get? .x10 = some (c.state))
    (arg11 : t.regs.get? .x11 = some (c.request))
    (arg13 : t.regs.get? .x13 = some (seenAddr c.state c.q))
    (arg14 : t.regs.get? .x14 = some (c.q.status))
    (arg15 : t.regs.get? .x15 = some (word c.q.peer))
    (arg16 : t.regs.get? .x16 = some (packed c.q)) :
    ∃ u, Segment c.base c.caller t (checkPath c) u ∧
      Live c p s u (if c.q.status = 2#64 then 33 else 14) ∧
      Ready s u ∧ u.mem = (spills c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (seenAddr c.state c.q) ∧
      u.regs.get? .x14 = some (c.q.status) ∧
      u.regs.get? .x15 = some (word c.q.peer) ∧
      u.regs.get? .x16 = some (word c.q.topic) := by
  let m10 := t
  have src10 : m10.regs.get? .x16 = some (packed c.q) := by
    simp (disch := decide) only [m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,topicBits e.valid,BitVec.add_zero]
  have ex10 := Slot.RISCV64.execute_slli (prepared c.base 10 m10) _ (.Regidx 16) (.Regidx 16) (packed c.q)
    (reg16 _ _ ((prepare_read (by decide)).trans src10)) (put16 _ _)
  let m11 := advanceRegister c.base 10 m10 .x16 ((packed c.q) <<< 32)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x16 ((packed c.q) <<< 32) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have src11 : m11.regs.get? .x16 = some (packed c.q <<< 32) := by
    simp (disch := decide) only [m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,topicBits e.valid,BitVec.add_zero]
  have ex11 := Slot.RISCV64.execute_srli (prepared c.base 11 m11) _ (.Regidx 16) (.Regidx 16) (packed c.q <<< 32)
    (reg16 _ _ ((prepare_read (by decide)).trans src11)) (put16 _ _)
  let m12 := advanceRegister c.base 11 m11 .x16 ((packed c.q <<< 32) >>> 32)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x16 ((packed c.q <<< 32) >>> 32) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have ex12 := Observed.RISCV64.execute_addi (prepared c.base 12 m12) _ (.Regidx 0) (.Regidx 17) 2 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 12 m12) = .ok 0#64 _ from rfl) (put17 _ _)
  let m13 := advanceRegister c.base 12 m12 .x17 (2#64)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x17 (2#64) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have bl : m13.regs.get? .x14 = some (c.q.status) := by
    simp (disch := decide) only [m13,m12,m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,topicBits e.valid,BitVec.add_zero]
  have br : m13.regs.get? .x17 = some (2#64) := by
    simp (disch := decide) only [m13,m12,m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,topicBits e.valid,BitVec.add_zero]
  let m14 := go c.base 13 33 m13 (c.q.status = 2#64)
  obtain ⟨h13,l14⟩ := l13.choose (j:=33) (k:=14) e rfl (c.q.status = 2#64) (branch13 e l13 bl br)
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have a11 : Ready s m11 := armed.advance _ _ _ _ rfl
  have a12 : Ready s m12 := a11.advance _ _ _ _ rfl
  have a13 : Ready s m13 := a12.advance _ _ _ _ rfl
  have a14 : Ready s m14 := a13.test _ _ _ _
  refine ⟨m14,r10 (r11 (r12 (r13 (.done _)))),l14,a14,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m14,m13,m12,m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,topicBits e.valid,BitVec.add_zero]
  · simp (disch := decide) only [m14,m13,m12,m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,topicBits e.valid,BitVec.add_zero]
  · simp (disch := decide) only [m14,m13,m12,m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,topicBits e.valid,BitVec.add_zero]
  · simp (disch := decide) only [m14,m13,m12,m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,topicBits e.valid,BitVec.add_zero]
  · simp (disch := decide) only [m14,m13,m12,m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,topicBits e.valid,BitVec.add_zero]
  · simp (disch := decide) only [m14,m13,m12,m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,topicBits e.valid,BitVec.add_zero]
  · simp (disch := decide) only [m14,m13,m12,m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,topicBits e.valid,BitVec.add_zero]

theorem checkValid (e : Boundary c p s)
    (l14 : Live c p s t 14) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (arg2 : t.regs.get? .x2 = some (c.frame))
    (arg10 : t.regs.get? .x10 = some (c.state))
    (arg11 : t.regs.get? .x11 = some (c.request))
    (arg13 : t.regs.get? .x13 = some (seenAddr c.state c.q))
    (arg14 : t.regs.get? .x14 = some (c.q.status))
    (arg15 : t.regs.get? .x15 = some (word c.q.peer))
    (arg16 : t.regs.get? .x16 = some (word c.q.topic)) :
    ∃ u, Segment c.base c.caller t (statusPath c) u ∧
      Live c p s u (if c.q.status ≠ 1#64 then 54 else 16) ∧
      Ready s u ∧ u.mem = (spills c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (seenAddr c.state c.q) ∧
      u.regs.get? .x15 = some (word c.q.peer) ∧
      u.regs.get? .x16 = some (word c.q.topic) := by
  let m14 := t
  have ex14 := Observed.RISCV64.execute_addi (prepared c.base 14 m14) _ (.Regidx 0) (.Regidx 17) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 14 m14) = .ok 0#64 _ from rfl) (put17 _ _)
  let m15 := advanceRegister c.base 14 m14 .x17 (1#64)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x17 (1#64) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have bl : m15.regs.get? .x14 = some (c.q.status) := by
    simp (disch := decide) only [m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,BitVec.add_zero]
  have br : m15.regs.get? .x17 = some (1#64) := by
    simp (disch := decide) only [m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,BitVec.add_zero]
  let m16 := go c.base 15 54 m15 (c.q.status ≠ 1#64)
  obtain ⟨h15,l16⟩ := l15.choose (j:=54) (k:=16) e rfl (c.q.status ≠ 1#64) (branch15 e l15 bl br)
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have a15 : Ready s m15 := armed.advance _ _ _ _ rfl
  have a16 : Ready s m16 := a15.test _ _ _ _
  refine ⟨m16,r14 (r15 (.done _)),l16,a16,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,BitVec.add_zero]
  · simp (disch := decide) only [m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,arg2,arg10,arg11,arg13,arg14,arg15,arg16,BitVec.add_zero]

end Libp2p.ScoreDuplicate.RISCV64
