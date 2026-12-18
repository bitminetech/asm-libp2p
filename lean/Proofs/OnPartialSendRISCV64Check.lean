import Proofs.OnPartialSendRISCV64Ready
noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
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



theorem checkPeer (e : Boundary c p s) (l12 : Live c p s t 12) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request)
    (handle : t.regs.get? .x13 = some c.q.handle) (ix : t.regs.get? .x14 = some (peer c.q))
    (range : index c.q < c.q.peers.count) :
    ∃ u, Segment c.base c.caller t (checkPath c) u ∧
      Live c p s u (if c.q.header (row c.q) ≠ expected c.q then 60 else 23) ∧
      u.mem = (spills c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧
      u.regs.get? .x14 = some (peer c.q) ∧ u.regs.get? .x15 = some (slotOffset c.q) ∧
      u.regs.get? .x17 = some (peerAddr c.state c.q) := by
  let m12 := t
  have spill : Delta p c.localMem.Contains s m12 := (spillChange e).same mem
  have ex12 := Observed.RISCV64.execute_addi (prepared c.base 12 m12) _ (.Regidx 0) (.Regidx 15) 184 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 12 m12) = .ok 0#64 _ from rfl) (put15 _ _)
  let m13 := advanceRegister c.base 12 m12 .x15 (184#64)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x15 (184#64) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have lhs13 : m13.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have rhs13 : m13.regs.get? .x15 = some (184#64) := by
    simp (disch := decide) only [m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have ex13 := ShellSize.RISCV64.execute_multiply (prepared c.base 13 m13) (.Regidx 14) (.Regidx 15) (.Regidx 15) _ _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs13)) (reg15 _ _ ((prepare_read (by decide)).trans rhs13)) (put15 _ _)
  let m14 := advanceRegister c.base 13 m13 .x15 (peer c.q * 184#64)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x15 (peer c.q * 184#64) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have ptr14 : m14.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have ok14 : c.readable (c.state+1328) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
  have read14 : loadWord p m14 (c.state+1328) = word c.q.peers.start := by
    exact (readFixed e 1328 (by decide) (spill.same rfl)).trans e.inputs.start
  let m15 := advanceRegister c.base 14 m14 .x16 (word c.q.peers.start)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.state) (a:=c.state+1328) (word:=word c.q.peers.start) e
    (.Regidx 10) (.Regidx 16) 1328 .x16 id rfl ok14 (alignRead e ok14) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr14))
    read14 put16 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.state+1328,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x10).map (fun y => (y + (1328#64),8))) = _
    rw [ptr14]; rfl
  have lhs15 : m15.regs.get? .x15 = some (peer c.q * 184#64) := by
    simp (disch := decide) only [m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have rhs15 : m15.regs.get? .x16 = some (word c.q.peers.start) := by
    simp (disch := decide) only [m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have ex15 := Observed.RISCV64.execute_add (prepared c.base 15 m15) _ (.Regidx 16) (.Regidx 15) (.Regidx 15) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs15)) (reg16 _ _ ((prepare_read (by decide)).trans rhs15)) (put15 _ _)
  let m16 := advanceRegister c.base 15 m15 .x15 (peer c.q * 184#64 + word c.q.peers.start)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x15 (peer c.q * 184#64 + word c.q.peers.start) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have lhs16 : m16.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have rhs16 : m16.regs.get? .x15 = some (slotOffset c.q) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have ex16 := Observed.RISCV64.execute_add (prepared c.base 16 m16) _ (.Regidx 15) (.Regidx 10) (.Regidx 17) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs16)) (reg15 _ _ ((prepare_read (by decide)).trans rhs16)) (put17 _ _)
  let m17 := advanceRegister c.base 16 m16 .x17 (c.state + slotOffset c.q)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x17 (c.state + slotOffset c.q) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have ptr17 : m17.regs.get? .x17 = some (peerAddr c.state c.q) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have ok17 : c.readable (peerAddr c.state c.q) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨range,rfl⟩)))))))⟩
  have read17 : loadWord p m17 (peerAddr c.state c.q) = c.q.header (row c.q) := by
    exact readHeader e range (spill.same rfl)
  let m18 := advanceRegister c.base 17 m17 .x5 (c.q.header (row c.q))
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=peerAddr c.state c.q) (a:=peerAddr c.state c.q) (word:=c.q.header (row c.q)) e
    (.Regidx 17) (.Regidx 5) 0 .x5 id rfl ok17 (alignRead e ok17) (BitVec.add_zero _)
    (reg17 _ _ ((prepare_read (by decide)).trans ptr17))
    read17 put5 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (peerAddr c.state c.q,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x17).map (fun y => (y + (0#64),8))) = _
    rw [ptr17]; simp
  have src18 : m18.regs.get? .x13 = some (c.q.handle) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have ex18 := Slot.RISCV64.execute_srli (prepared c.base 18 m18) _ (.Regidx 13) (.Regidx 13) (c.q.handle)
    (reg13 _ _ ((prepare_read (by decide)).trans src18)) (put13 _ _)
  let m19 := advanceRegister c.base 18 m18 .x13 ((c.q.handle) >>> 32)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x13 ((c.q.handle) >>> 32) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have ex19 := Observed.RISCV64.execute_addi (prepared c.base 19 m19) _ (.Regidx 0) (.Regidx 16) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 19 m19) = .ok 0#64 _ from rfl) (put16 _ _)
  let m20 := advanceRegister c.base 19 m19 .x16 (1#64)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x16 (1#64) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have src20 : m20.regs.get? .x16 = some (1#64) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have ex20 := Slot.RISCV64.execute_slli (prepared c.base 20 m20) _ (.Regidx 16) (.Regidx 16) (1#64)
    (reg16 _ _ ((prepare_read (by decide)).trans src20)) (put16 _ _)
  let m21 := advanceRegister c.base 20 m20 .x16 ((1#64) <<< 32)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x16 ((1#64) <<< 32) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have lhs21 : m21.regs.get? .x13 = some ((c.q.handle >>> 32)) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have rhs21 : m21.regs.get? .x16 = some (0x100000000#64) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have ex21 := Observed.RISCV64.execute_add (prepared c.base 21 m21) _ (.Regidx 16) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs21)) (reg16 _ _ ((prepare_read (by decide)).trans rhs21)) (put13 _ _)
  let m22 := advanceRegister c.base 21 m21 .x13 ((c.q.handle >>> 32) + 0x100000000#64)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x13 ((c.q.handle >>> 32) + 0x100000000#64) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have bl : m22.regs.get? .x5 = some (c.q.header (row c.q)) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  have br : m22.regs.get? .x13 = some (expected c.q) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  let m23 := go c.base 22 60 m22 (c.q.header (row c.q) ≠ expected c.q)
  obtain ⟨h22,l23⟩ := l22.choose (j:=60) (k:=23) e rfl (c.q.header (row c.q) ≠ expected c.q) (branch22 e l22 bl br)
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  refine ⟨m23,r12 (r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (r21 (r22 (.done _))))))))))),l23,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,handle,ix,peerAddr,slotOffset,expected,BitVec.add_zero] <;> rfl

end Libp2p.OnPartialSend.RISCV64
