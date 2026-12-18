import Proofs.OnOpenStreamRISCV64Ranges
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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

variable {m n h : Machine}


theorem stepInspect (e : Boundary c p s) (nz : peer c.q ≠ 0)
    (owner : loadWord p h (c.state+peer c.q+8) = word c.q.stream.table.owner)
    (table : loadWord p h (c.state+1296) = word c.q.stream.table.connections)
    (header : loadWord p (connected c p h) (c.state+conn c.q) = c.q.connectionHeader) (l12 : Live c p s t 12) (mem : t.mem = h.mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k14 : t.regs.get? .x14 = some (peer c.q)) :
    ∃ u, Segment c.base c.caller t (inspectPath c) u ∧ Live c p s u (if phase c.q ≠ 6#64 then 68 else 25) ∧
      u.mem = (connected c p h).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) := by
  let m12 := t
  have ptr12 : m12.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have ok12 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read12 : loadWord p m12 (c.frame+16) = c.state := by
    exact keep16 e (t:=m12) (st.same rfl)
  let m13 := advanceRegister c.base 12 m12 .x10 (c.state)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok12 (alignRead e ok12) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr12))
    read12 put10 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.frame+16,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr12]; rfl
  have lhs13 : m13.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have rhs13 : m13.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have ex13 := Observed.RISCV64.execute_add (prepared c.base 13 m13) _ (.Regidx 10) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs13)) (reg10 _ _ ((prepare_read (by decide)).trans rhs13)) (put14 _ _)
  rw [show (peer c.q) + (c.state) = c.state+peer c.q from BitVec.add_comm _ _] at ex13
  let m14 := advanceRegister c.base 13 m13 .x14 (c.state+peer c.q)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x14 (c.state+peer c.q) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have ptr14 : m14.regs.get? .x14 = some (c.state+peer c.q) := by
    simp (disch := decide) only [m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have ok14 : c.readable (c.state+peer c.q+8) 8 := ⟨rfl,.inl (peerWrite e nz)⟩
  have read14 : loadWord p m14 (c.state+peer c.q+8) = word c.q.stream.table.owner := by
    rw [sameRead p (show m14.mem = (h).mem from mem)]
    exact owner
  let m15 := advanceRegister c.base 14 m14 .x15 (word c.q.stream.table.owner)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.state+peer c.q) (a:=c.state+peer c.q+8) (word:=word c.q.stream.table.owner) e
    (.Regidx 14) (.Regidx 15) 8 .x15 id rfl ok14 (alignRead e ok14) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr14))
    read14 put15 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.state+peer c.q+8,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x14).map (fun y => (y + (8#64),8))) = _
    rw [ptr14]; rfl
  have ex15 := Observed.RISCV64.execute_addi (prepared c.base 15 m15) _ (.Regidx 0) (.Regidx 16) 1680 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 15 m15) = .ok 0#64 _ from rfl) (put16 _ _)
  let m16 := advanceRegister c.base 15 m15 .x16 (1680#64)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x16 (1680#64) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have lhs16 : m16.regs.get? .x15 = some (word c.q.stream.table.owner) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have rhs16 : m16.regs.get? .x16 = some (1680#64) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have ex16 := ShellSize.RISCV64.execute_multiply (prepared c.base 16 m16) (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs16)) (reg16 _ _ ((prepare_read (by decide)).trans rhs16)) (put15 _ _)
  let m17 := advanceRegister c.base 16 m16 .x15 (word c.q.stream.table.owner * 1680#64)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x15 (word c.q.stream.table.owner * 1680#64) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have ptr17 : m17.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have ok17 : c.readable (c.state+1296) 8 := ⟨rfl,.inl (baseWrite e 1296 (by decide) (by decide))⟩
  have read17 : loadWord p m17 (c.state+1296) = word c.q.stream.table.connections := by
    rw [sameRead p (show m17.mem = (h).mem from mem)]
    exact table
  let m18 := advanceRegister c.base 17 m17 .x14 (word c.q.stream.table.connections)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.state) (a:=c.state+1296) (word:=word c.q.stream.table.connections) e
    (.Regidx 10) (.Regidx 14) 1296 .x14 id rfl ok17 (alignRead e ok17) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr17))
    read17 put14 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.state+1296,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x10).map (fun y => (y + (1296#64),8))) = _
    rw [ptr17]; rfl
  have lhs18 : m18.regs.get? .x14 = some (word c.q.stream.table.connections) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have rhs18 : m18.regs.get? .x15 = some (word c.q.stream.table.owner * 1680#64) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have ex18 := Observed.RISCV64.execute_add (prepared c.base 18 m18) _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs18)) (reg15 _ _ ((prepare_read (by decide)).trans rhs18)) (put14 _ _)
  rw [show word c.q.stream.table.connections + word c.q.stream.table.owner * 1680#64 = conn c.q by simp [conn,StreamOpen.conn,StreamOpen.create,StreamNew.conn,StreamNew.word,word,BitVec.ofNat_add,BitVec.ofNat_mul]] at ex18
  let m19 := advanceRegister c.base 18 m18 .x14 (conn c.q)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x14 (conn c.q) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have ptr19 : m19.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have val19 : m19.regs.get? .x14 = some (conn c.q) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  let m20 := storeAdvanced p c.base 19 m19 (c.frame+48) (conn c.q)
  have ok19 : c.writable (c.frame+48) := (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))
  obtain ⟨h19,l20⟩ := l19.store (j:=20) (word:=conn c.q) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 14) (.Regidx 2) 48 rfl ok19 (alignWrite e ok19) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr19))
    (reg14 _ _ ((prepare_read (by decide)).trans val19)) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+48,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr19]; rfl
  have mem19 : m19.mem = (h).mem := mem
  have lhs20 : m20.regs.get? .x14 = some (conn c.q) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have rhs20 : m20.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have ex20 := Observed.RISCV64.execute_add (prepared c.base 20 m20) _ (.Regidx 10) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs20)) (reg10 _ _ ((prepare_read (by decide)).trans rhs20)) (put14 _ _)
  rw [show (conn c.q) + (c.state) = c.state+conn c.q from BitVec.add_comm _ _] at ex20
  let m21 := advanceRegister c.base 20 m20 .x14 (c.state+conn c.q)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x14 (c.state+conn c.q) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have mem21 : m21.mem = (connected c p h).mem := (storeEq mem19 (c.frame+48) (conn c.q) p)
  have ptr21 : m21.regs.get? .x14 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have ok21 : c.readable (c.state+conn c.q) 8 := ⟨rfl,.inl (connWrite e nz)⟩
  have read21 : loadWord p m21 (c.state+conn c.q) = c.q.connectionHeader := by
    rw [sameRead p (show m21.mem = (connected c p h).mem from mem21)]
    exact header
  let m22 := advanceRegister c.base 21 m21 .x15 (c.q.connectionHeader)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q) (word:=c.q.connectionHeader) e
    (.Regidx 14) (.Regidx 15) 0 .x15 id rfl ok21 (alignRead e ok21) (BitVec.add_zero _)
    (reg14 _ _ ((prepare_read (by decide)).trans ptr21))
    read21 put15 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (c.state+conn c.q,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x14).map (fun y => (y + (0#64),8))) = _
    rw [ptr21]; simp
  have src22 : m22.regs.get? .x15 = some (c.q.connectionHeader) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have ex22 := Slot.RISCV64.execute_srli (prepared c.base 22 m22) _ (.Regidx 15) (.Regidx 15) (c.q.connectionHeader)
    (reg15 _ _ ((prepare_read (by decide)).trans src22)) (put15 _ _)
  let m23 := advanceRegister c.base 22 m22 .x15 ((c.q.connectionHeader) >>> 32)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x15 ((c.q.connectionHeader) >>> 32) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have ex23 := Observed.RISCV64.execute_addi (prepared c.base 23 m23) _ (.Regidx 0) (.Regidx 16) 6 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 23 m23) = .ok 0#64 _ from rfl) (put16 _ _)
  let m24 := advanceRegister c.base 23 m23 .x16 (6#64)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x16 (6#64) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have bl : m24.regs.get? .x15 = some (phase c.q) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  have br : m24.regs.get? .x16 = some (6#64) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  let m25 := go c.base 24 68 m24 (phase c.q ≠ 6#64)
  obtain ⟨h24,l25⟩ := l24.choose (j:=68) (k:=25) e rfl (phase c.q ≠ 6#64) (branch24 e l24 bl br)
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  refine ⟨m25,r12 (r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (.done _))))))))))))),l25,(go_mem _ 24 68 m24 (phase c.q ≠ 6#64)).trans mem21,?_,?_⟩
  · simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k14,BitVec.add_zero] <;> rfl

end Libp2p.OnOpenStream.RISCV64
