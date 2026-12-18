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


theorem stepPlan (e : Boundary c p s)  (l28 : Live c p s t 28) (mem : t.mem = (cleared c p s).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (planPath c) u ∧ Live c p s u 37 ∧
      u.mem = (storeWord p (cleared c p s) (c.frame+48) (conn c.q)).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) := by
  let m28 := t
  have ptr28 : m28.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok28 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read28 : loadWord p m28 (c.frame+16) = c.state := by
    exact keep16 e (t:=m28) (st.same rfl)
  let m29 := advanceRegister c.base 28 m28 .x10 (c.state)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok28 (alignRead e ok28) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr28))
    read28 put10 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame+16,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr28]; rfl
  have ptr29 : m29.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok29 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  have read29 : loadWord p m29 (c.frame+32) = peer c.q := by
    exact keep32 e (t:=m29) (st.same rfl)
  let m30 := advanceRegister c.base 29 m29 .x14 (peer c.q)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.frame) (a:=c.frame+32) (word:=peer c.q) e
    (.Regidx 2) (.Regidx 14) 32 .x14 id rfl ok29 (alignRead e ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr29))
    read29 put14 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+32,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr29]; rfl
  have lhs30 : m30.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have rhs30 : m30.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ex30 := Observed.RISCV64.execute_add (prepared c.base 30 m30) _ (.Regidx 10) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs30)) (reg10 _ _ ((prepare_read (by decide)).trans rhs30)) (put14 _ _)
  rw [show (peer c.q) + (c.state) = c.state+peer c.q from BitVec.add_comm _ _] at ex30
  let m31 := advanceRegister c.base 30 m30 .x14 (c.state+peer c.q)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x14 (c.state+peer c.q) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have ptr31 : m31.regs.get? .x14 = some (c.state+peer c.q) := by
    simp (disch := decide) only [m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok31 : c.readable (c.state+peer c.q+8) 8 := ⟨rfl,.inl (peerWrite e 8 (by decide) (by decide))⟩
  have read31 : loadWord p m31 (c.state+peer c.q+8) = word c.q.stream.table.owner := by
    have eq : m31.mem = (cleared c p s).mem := mem
    rw [sameRead p eq]
    exact e.clearedInputs.primary
  let m32 := advanceRegister c.base 31 m31 .x15 (word c.q.stream.table.owner)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=c.state+peer c.q) (a:=c.state+peer c.q+8) (word:=word c.q.stream.table.owner) e
    (.Regidx 14) (.Regidx 15) 8 .x15 id rfl ok31 (alignRead e ok31) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr31))
    read31 put15 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (c.state+peer c.q+8,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x14).map (fun y => (y + (8#64),8))) = _
    rw [ptr31]; rfl
  have ex32 := Observed.RISCV64.execute_addi (prepared c.base 32 m32) _ (.Regidx 0) (.Regidx 16) 1680 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 32 m32) = .ok 0#64 _ from rfl) (put16 _ _)
  let m33 := advanceRegister c.base 32 m32 .x16 (1680#64)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x16 (1680#64) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have lhs33 : m33.regs.get? .x15 = some (word c.q.stream.table.owner) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have rhs33 : m33.regs.get? .x16 = some (1680#64) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ex33 := ShellSize.RISCV64.execute_multiply (prepared c.base 33 m33) (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs33)) (reg16 _ _ ((prepare_read (by decide)).trans rhs33)) (put15 _ _)
  let m34 := advanceRegister c.base 33 m33 .x15 (word c.q.stream.table.owner * 1680#64)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x15 (word c.q.stream.table.owner * 1680#64) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have ptr34 : m34.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok34 : c.readable (c.state+1296) 8 := ⟨rfl,.inl (baseWrite e 1296 (by decide) (by decide))⟩
  have read34 : loadWord p m34 (c.state+1296) = word c.q.stream.table.connections := by
    have eq : m34.mem = (cleared c p s).mem := mem
    rw [sameRead p eq]
    exact e.clearedInputs.table
  let m35 := advanceRegister c.base 34 m34 .x14 (word c.q.stream.table.connections)
  obtain ⟨h34,l35⟩ := l34.load (j:=35) (ptr:=c.state) (a:=c.state+1296) (word:=word c.q.stream.table.connections) e
    (.Regidx 10) (.Regidx 14) 1296 .x14 id rfl ok34 (alignRead e ok34) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr34))
    read34 put14 rfl (by decide) rfl
  have r34 : Recorded c (event c.base 34 (some (c.state+1296,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x10).map (fun y => (y + (1296#64),8))) = _
    rw [ptr34]; rfl
  have lhs35 : m35.regs.get? .x14 = some (word c.q.stream.table.connections) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have rhs35 : m35.regs.get? .x15 = some (word c.q.stream.table.owner * 1680#64) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ex35 := Observed.RISCV64.execute_add (prepared c.base 35 m35) _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs35)) (reg15 _ _ ((prepare_read (by decide)).trans rhs35)) (put14 _ _)
  rw [show word c.q.stream.table.connections + word c.q.stream.table.owner * 1680#64 = conn c.q by simp [conn,StreamOpen.conn,StreamOpen.create,StreamNew.conn,StreamNew.word,word,BitVec.ofNat_add,BitVec.ofNat_mul]] at ex35
  let m36 := advanceRegister c.base 35 m35 .x14 (conn c.q)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x14 (conn c.q) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have ptr36 : m36.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have val36 : m36.regs.get? .x14 = some (conn c.q) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  let m37 := storeAdvanced p c.base 36 m36 (c.frame+48) (conn c.q)
  have ok36 : c.writable (c.frame+48) := (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))
  obtain ⟨h36,l37⟩ := l36.store (j:=37) (word:=conn c.q) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 14) (.Regidx 2) 48 rfl ok36 (alignWrite e ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr36))
    (reg14 _ _ ((prepare_read (by decide)).trans val36)) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+48,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr36]; rfl
  have mem36 : m36.mem = (cleared c p s).mem := mem
  refine ⟨m37,r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (r36 (.done _))))))))),l37,(storeEq mem36 (c.frame+48) (conn c.q) p),?_,?_⟩
  · simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.GossipPeerUp.RISCV64
