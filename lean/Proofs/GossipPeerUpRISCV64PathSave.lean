import Proofs.GossipPeerUpRISCV64Ranges
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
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

variable {m n : Machine}


theorem stepSave (e : Boundary c p s)   :
    ∃ u, Segment c.base c.caller s (savePath c) u ∧ Stable p s u ∧ lookupArgs c p s u := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-112#12) input
  have adjust : c.stack + (-112#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have ptr1 : m1.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have val1 : m1.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  let m2 := storeAdvanced p c.base 1 m1 (c.frame+8) (c.caller)
  have ok1 : c.writable (c.frame+8) := (.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (word:=c.caller) (ptr:=c.frame) (a:=c.frame+8) e
    (.Regidx 1) (.Regidx 2) 8 rfl ok1 (alignWrite e ok1) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr1))
    (read_x1 _ _ ((prepare_read (by decide)).trans val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame+8,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr1]; rfl
  have ptr2 : m2.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have val2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+16) (c.state)
  have ok2 : c.writable (c.frame+16) := (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (word:=c.state) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 10) (.Regidx 2) 16 rfl ok2 (alignWrite e ok2) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr2))
    (reg10 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+16,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr2]; rfl
  have ptr3 : m3.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have val3 : m3.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+24) (c.request)
  have ok3 : c.writable (c.frame+24) := (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=c.request) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 11) (.Regidx 2) 24 rfl ok3 (alignWrite e ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg11 _ _ ((prepare_read (by decide)).trans val3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+24,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr3]; rfl
  have d0 := Delta.refl p c.localMem.Contains s
  have d1 := Delta.set e d0 (.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8)) (fun _ g => framePart e (i:=8) (by decide) g) c.caller
  have d2 := Delta.set e d1 (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16)) (fun _ g => framePart e (i:=16) (by decide) g) c.state
  have d3 := Delta.set e d2 (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24)) (fun _ g => framePart e (i:=24) (by decide) g) c.request
  have saved : Delta p c.localMem.Contains s m4 := d3.same rfl
  have ptr4 : m4.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have ok4 : c.readable (c.request) 8 := ⟨rfl,.inr rfl⟩
  have read4 : loadWord p m4 (c.request) = word c.q.index := by
    have h := requestAt e (saved.widen (fun _ a => .inl a)) 0 (by decide)
    simpa [word,e.inputs.index] using h
  let m5 := advanceRegister c.base 4 m4 .x15 (word c.q.index)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.request) (a:=c.request) (word:=word c.q.index) e
    (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok4 (alignRead e ok4) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr4))
    read4 put15 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.request,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr4]; simp
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 5 m5) _ (.Regidx 0) (.Regidx 16) 184 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 5 m5) = .ok 0#64 _ from rfl) (put16 _ _)
  let m6 := advanceRegister c.base 5 m5 .x16 (184#64)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x16 (184#64) rfl (by decide) rfl ex5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have lhs6 : m6.regs.get? .x15 = some (word c.q.index) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have rhs6 : m6.regs.get? .x16 = some (184#64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have ex6 := ShellSize.RISCV64.execute_multiply (prepared c.base 6 m6) (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs6)) (reg16 _ _ ((prepare_read (by decide)).trans rhs6)) (put15 _ _)
  let m7 := advanceRegister c.base 6 m6 .x15 (word c.q.index * 184#64)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x15 (word c.q.index * 184#64) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have ptr7 : m7.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have ok7 : c.readable (c.state+1328) 8 := ⟨rfl,.inl (baseWrite e 1328 (by decide) (by decide))⟩
  have read7 : loadWord p m7 (c.state+1328) = word c.q.peers := by
    have h : Delta p c.localMem.Contains s m7 := saved.same rfl
    exact (Delta.read e h (fun _ h => .inl h) (a:=c.state+1328)
      (fun _ a => .inr (.inl (statePart e (i:=1328) (by have := stateFit e.valid; omega) a)))
      (fun _ a g => e.disjoint _ (statePart e (i:=1328) (by have := stateFit e.valid; omega) a) g)).trans e.inputs.peers
  let m8 := advanceRegister c.base 7 m7 .x14 (word c.q.peers)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.state) (a:=c.state+1328) (word:=word c.q.peers) e
    (.Regidx 10) (.Regidx 14) 1328 .x14 id rfl ok7 (alignRead e ok7) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr7))
    read7 put14 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.state+1328,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x10).map (fun y => (y + (1328#64),8))) = _
    rw [ptr7]; rfl
  have lhs8 : m8.regs.get? .x14 = some (word c.q.peers) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have rhs8 : m8.regs.get? .x15 = some (word c.q.index * 184#64) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have ex8 := Observed.RISCV64.execute_add (prepared c.base 8 m8) _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs8)) (reg15 _ _ ((prepare_read (by decide)).trans rhs8)) (put14 _ _)
  rw [show word c.q.peers + word c.q.index * 184#64 = peer c.q by simp [peer,word,BitVec.ofNat_add,BitVec.ofNat_mul]] at ex8
  let m9 := advanceRegister c.base 8 m8 .x14 (peer c.q)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x14 (peer c.q) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have ptr9 : m9.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have val9 : m9.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  let m10 := storeAdvanced p c.base 9 m9 (c.frame+32) (peer c.q)
  have ok9 : c.writable (c.frame+32) := (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (word:=peer c.q) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 14) (.Regidx 2) 32 rfl ok9 (alignWrite e ok9) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr9))
    (reg14 _ _ ((prepare_read (by decide)).trans val9)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+32,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr9]; rfl
  have lhs10 : m10.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have rhs10 : m10.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have ex10 := Observed.RISCV64.execute_add (prepared c.base 10 m10) _ (.Regidx 10) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs10)) (reg10 _ _ ((prepare_read (by decide)).trans rhs10)) (put14 _ _)
  rw [show (peer c.q) + (c.state) = c.state+peer c.q from BitVec.add_comm _ _] at ex10
  let m11 := advanceRegister c.base 10 m10 .x14 (c.state+peer c.q)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x14 (c.state+peer c.q) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have ex11 := Observed.RISCV64.execute_addi (prepared c.base 11 m11) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 11 m11) = .ok 0#64 _ from rfl) (put13 _ _)
  let m12 := advanceRegister c.base 11 m11 .x13 (0#64)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x13 (0#64) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have ptr12 : m12.regs.get? .x14 = some (c.state+peer c.q) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have val12 : m12.regs.get? .x13 = some (0#64) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  let m13 := storeAdvanced p c.base 12 m12 (c.state+peer c.q+168) (0#64)
  have ok12 : c.writable (c.state+peer c.q+168) := (peerWrite e 168 (by decide) (by decide))
  obtain ⟨h12,l13⟩ := l12.store (j:=13) (word:=0#64) (ptr:=c.state+peer c.q) (a:=c.state+peer c.q+168) e
    (.Regidx 13) (.Regidx 14) 168 rfl ok12 (alignWrite e ok12) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr12))
    (reg13 _ _ ((prepare_read (by decide)).trans val12)) rfl
  have r12 : Recorded c (event c.base 12 (some (c.state+peer c.q+168,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x14).map (fun y => (y + (168#64),8))) = _
    rw [ptr12]; rfl
  have ptr13 : m13.regs.get? .x14 = some (c.state+peer c.q) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have val13 : m13.regs.get? .x13 = some (0#64) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  let m14 := storeAdvanced p c.base 13 m13 (c.state+peer c.q+176) (0#64)
  have ok13 : c.writable (c.state+peer c.q+176) := (peerWrite e 176 (by decide) (by decide))
  obtain ⟨h13,l14⟩ := l13.store (j:=14) (word:=0#64) (ptr:=c.state+peer c.q) (a:=c.state+peer c.q+176) e
    (.Regidx 13) (.Regidx 14) 176 rfl ok13 (alignWrite e ok13) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr13))
    (reg13 _ _ ((prepare_read (by decide)).trans val13)) rfl
  have r13 : Recorded c (event c.base 13 (some (c.state+peer c.q+176,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x14).map (fun y => (y + (176#64),8))) = _
    rw [ptr13]; rfl
  have src14 : m14.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have ex14 := Observed.RISCV64.execute_addi (prepared c.base 14 m14) _ (.Regidx 2) (.Regidx 12) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src14)) (put12 _ _)
  let m15 := advanceRegister c.base 14 m14 .x12 (c.frame+48)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x12 (c.frame+48) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have mem12 : m12.mem = (spills c p s).mem := rfl
  let m16 := enterLookup c.base m15
  obtain ⟨h15,stable⟩ := transferLookup e l15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  refine ⟨m16,r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (r15 (.done _)))))))))))))))),stable,⟨?_,?_,?_,?_,?_⟩,?_,(storeEq (storeEq mem12 (c.state+peer c.q+168) (0#64) p) (c.state+peer c.q+176) (0#64) p)⟩
  · exact read_put _ _ _
  · unfold m16 enterLookup
    rw [read_put_other _ _ _ _ (by decide),read_put,linkLookup]
  · simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,e.statePtr,e.requestPtr,e.returnPtr,e.stackPtr,BitVec.add_zero] <;> rfl

end Libp2p.GossipPeerUp.RISCV64
