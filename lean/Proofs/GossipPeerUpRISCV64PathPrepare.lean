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


theorem stepPrepare (e : Boundary c p s)  (l16 : Live c p s t 16) (mem : t.mem = (located c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (preparePath c) u ∧ Stable p s u ∧ wipeArgs c p s u := by
  let m16 := t
  have ptr16 : m16.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok16 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read16 : loadWord p m16 (c.frame+16) = c.state := by
    exact keep16 e (t:=m16) (st.same rfl)
  let m17 := advanceRegister c.base 16 m16 .x11 (c.state)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok16 (alignRead e ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr16))
    read16 put11 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+16,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr16]; rfl
  have ptr17 : m17.regs.get? .x11 = some (c.state) := by
    simp (disch := decide) only [m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok17 : c.readable (c.state+1176) 8 := ⟨rfl,.inl (baseWrite e 1176 (by decide) (by decide))⟩
  have read17 : loadWord p m17 (c.state+1176) = word c.q.width := by
    have eq : m17.mem = (located c p s).mem := mem
    rw [sameRead p eq]
    have h := stateFit e.valid
    exact (preserved e (m:=lookupMem c p s) (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))
      (a:=c.state+1176) (fun _ a => .inr (.inl (statePart e (i:=1176) (by omega) a)))
      (fun _ a b => e.disjoint _ (statePart e (i:=1176) (by omega) a) (framePart e (i:=48) (by decide) b)) (ring c.q)).trans e.resetInputs.slots
  let m18 := advanceRegister c.base 17 m17 .x15 (word c.q.width)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.state) (a:=c.state+1176) (word:=word c.q.width) e
    (.Regidx 11) (.Regidx 15) 1176 .x15 id rfl ok17 (alignRead e ok17) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr17))
    read17 put15 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.state+1176,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map (fun y => (y + (1176#64),8))) = _
    rw [ptr17]; rfl
  have ex18 := Observed.RISCV64.execute_addi (prepared c.base 18 m18) _ (.Regidx 0) (.Regidx 16) 48 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 18 m18) = .ok 0#64 _ from rfl) (put16 _ _)
  let m19 := advanceRegister c.base 18 m18 .x16 (48#64)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x16 (48#64) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have lhs19 : m19.regs.get? .x15 = some (word c.q.width) := by
    simp (disch := decide) only [m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have rhs19 : m19.regs.get? .x16 = some (48#64) := by
    simp (disch := decide) only [m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ex19 := ShellSize.RISCV64.execute_multiply (prepared c.base 19 m19) (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs19)) (reg16 _ _ ((prepare_read (by decide)).trans rhs19)) (put15 _ _)
  rw [show word c.q.width * 48#64 = word (bytes c.q) by simp [bytes,DwRing.recordSize,word,BitVec.ofNat_mul]] at ex19
  let m20 := advanceRegister c.base 19 m19 .x15 (word (bytes c.q))
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x15 (word (bytes c.q)) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have ptr20 : m20.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have val20 : m20.regs.get? .x15 = some (word (bytes c.q)) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  let m21 := storeAdvanced p c.base 20 m20 (c.frame+56) (word (bytes c.q))
  have ok20 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))
  obtain ⟨h20,l21⟩ := l20.store (j:=21) (word:=word (bytes c.q)) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 15) (.Regidx 2) 56 rfl ok20 (alignWrite e ok20) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr20))
    (reg15 _ _ ((prepare_read (by decide)).trans val20)) rfl
  have r20 : Recorded c (event c.base 20 (some (c.frame+56,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr20]; rfl
  have ex21 := Observed.RISCV64.execute_addi (prepared c.base 21 m21) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 21 m21) = .ok 0#64 _ from rfl) (put13 _ _)
  let m22 := advanceRegister c.base 21 m21 .x13 (0#64)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x13 (0#64) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have ptr22 : m22.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have val22 : m22.regs.get? .x13 = some (0#64) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  let m23 := storeAdvanced p c.base 22 m22 (c.frame+64) (0#64)
  have ok22 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))
  obtain ⟨h22,l23⟩ := l22.store (j:=23) (word:=0#64) (ptr:=c.frame) (a:=c.frame+64) e
    (.Regidx 13) (.Regidx 2) 64 rfl ok22 (alignWrite e ok22) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr22))
    (reg13 _ _ ((prepare_read (by decide)).trans val22)) rfl
  have r22 : Recorded c (event c.base 22 (some (c.frame+64,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr22]; rfl
  have ptr23 : m23.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have val23 : m23.regs.get? .x15 = some (word (bytes c.q)) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  let m24 := storeAdvanced p c.base 23 m23 (c.frame+72) (word (bytes c.q))
  have ok23 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))
  obtain ⟨h23,l24⟩ := l23.store (j:=24) (word:=word (bytes c.q)) (ptr:=c.frame) (a:=c.frame+72) e
    (.Regidx 15) (.Regidx 2) 72 rfl ok23 (alignWrite e ok23) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr23))
    (reg15 _ _ ((prepare_read (by decide)).trans val23)) rfl
  have r23 : Recorded c (event c.base 23 (some (c.frame+72,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr23]; rfl
  have mem20 : m20.mem = (located c p s).mem := mem
  have mdesc : m24.mem = (wipeMem c p s).mem := (storeEq (storeEq (storeEq mem20 (c.frame+56) (word (bytes c.q)) p) (c.frame+64) (0#64) p) (c.frame+72) (word (bytes c.q)) p)
  have ptr24 : m24.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok24 : c.readable (c.frame+48) 8 := ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩
  have read24 : loadWord p m24 (c.frame+48) = ring c.q := by
    have a := congrFun (sameRead p mdesc) (c.frame+48)
    unfold wipeMem descriptor at a
    have a := a.trans (readLater e _ 48 72 (by decide) (by decide) (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72)) (word (bytes c.q)))
    have a := a.trans (readLater e _ 48 64 (by decide) (by decide) (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64)) (0#64))
    have a := a.trans (readLater e _ 48 56 (by decide) (by decide) (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56)) (word (bytes c.q)))
    exact a.trans (latest e (lookupMem c p s) (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48)) (ring c.q))
  let m25 := advanceRegister c.base 24 m24 .x14 (ring c.q)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.frame) (a:=c.frame+48) (word:=ring c.q) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok24 (alignRead e ok24) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr24))
    read24 put14 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+48,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr24]; rfl
  have lhs25 : m25.regs.get? .x11 = some (c.state) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have rhs25 : m25.regs.get? .x14 = some (ring c.q) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ex25 := Observed.RISCV64.execute_add (prepared c.base 25 m25) _ (.Regidx 14) (.Regidx 11) (.Regidx 11) _ _
    (reg11 _ _ ((prepare_read (by decide)).trans lhs25)) (reg14 _ _ ((prepare_read (by decide)).trans rhs25)) (put11 _ _)
  let m26 := advanceRegister c.base 25 m25 .x11 (c.state + ring c.q)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x11 (c.state + ring c.q) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have src26 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ex26 := Observed.RISCV64.execute_addi (prepared c.base 26 m26) _ (.Regidx 2) (.Regidx 10) 56 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src26)) (put10 _ _)
  let m27 := advanceRegister c.base 26 m26 .x10 (c.frame+56)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x10 (c.frame+56) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  let m28 := enterWipe c.base m27
  obtain ⟨h27,stable⟩ := transferWipe e l27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  refine ⟨m28,r16 (r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (r26 (r27 (.done _)))))))))))),stable,⟨?_,?_,?_,?_,?_⟩,mdesc⟩
  · exact read_put _ _ _
  · unfold m28 enterWipe
    rw [read_put_other _ _ _ _ (by decide),read_put,linkWipe]
  · simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.GossipPeerUp.RISCV64
