import Proofs.OnPartialScoreRISCV64Start
noncomputable section
namespace Libp2p.OnPartialScore.RISCV64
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



theorem checkPeer (e : Boundary c p s) (lt : index c.q < c.q.peers.count)
    (l9 : Live c p s t 9) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (a : t.regs.get? .x11 = some c.request) (hh : t.regs.get? .x13 = some c.q.handle)
    (ix : t.regs.get? .x14 = some (peer c.q)) :
    ∃ u, Segment c.base c.caller t (checkPath c) u ∧
      Live c p s u (if c.q.header (row c.q) ≠ expected c.q then 36 else 20) ∧
      Ready s u ∧ u.mem = (spills c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧
      u.regs.get? .x14 = some (peer c.q) := by
  let m9 := t
  have ex9 := Observed.RISCV64.execute_addi (prepared c.base 9 m9) _ (.Regidx 0) (.Regidx 15) 184 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 9 m9) = .ok 0#64 _ from rfl) (put15 _ _)
  let m10 := advanceRegister c.base 9 m9 .x15 (184#64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x15 (184#64) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have lhs10 : m10.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have rhs10 : m10.regs.get? .x15 = some (184#64) := by
    simp (disch := decide) only [m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have ex10 := ShellSize.RISCV64.execute_multiply (prepared c.base 10 m10) (.Regidx 14) (.Regidx 15) (.Regidx 15) _ _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs10)) (reg15 _ _ ((prepare_read (by decide)).trans rhs10)) (put15 _ _)
  let m11 := advanceRegister c.base 10 m10 .x15 (peer c.q * 184#64)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x15 (peer c.q * 184#64) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have ptr11 : m11.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have ok11 : c.readable (c.state+1328) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read11 : loadWord p m11 (c.state+1328) = word c.q.peers.start := by
    exact (readFixed e 1328 (by decide) ((spillChange e).same mem)).trans e.inputs.start
  let m12 := advanceRegister c.base 11 m11 .x16 (word c.q.peers.start)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=(c.state)) (a:=c.state+1328) (word:=word c.q.peers.start) e
    (.Regidx 10) (.Regidx 16) 1328 .x16 id rfl ok11 (alignRead e ok11) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr11))
    read11 put16 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.state+1328,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x10).map (fun y => (y + (1328#64),8))) = _
    rw [ptr11]; rfl
  have lhs12 : m12.regs.get? .x15 = some (peer c.q * 184#64) := by
    simp (disch := decide) only [m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have rhs12 : m12.regs.get? .x16 = some (word c.q.peers.start) := by
    simp (disch := decide) only [m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have ex12 := Observed.RISCV64.execute_add (prepared c.base 12 m12) _ (.Regidx 16) (.Regidx 15) (.Regidx 15) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs12)) (reg16 _ _ ((prepare_read (by decide)).trans rhs12)) (put15 _ _)
  let m13 := advanceRegister c.base 12 m12 .x15 (peer c.q * 184#64 + word c.q.peers.start)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x15 (peer c.q * 184#64 + word c.q.peers.start) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have lhs13 : m13.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have rhs13 : m13.regs.get? .x15 = some ((peer c.q * 184#64 + word c.q.peers.start)) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have ex13 := Observed.RISCV64.execute_add (prepared c.base 13 m13) _ (.Regidx 15) (.Regidx 10) (.Regidx 15) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs13)) (reg15 _ _ ((prepare_read (by decide)).trans rhs13)) (put15 _ _)
  let m14 := advanceRegister c.base 13 m13 .x15 (peerAddr c.state c.q)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x15 (peerAddr c.state c.q) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have ptr14 : m14.regs.get? .x15 = some (peerAddr c.state c.q) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have ok14 : c.readable (peerAddr c.state c.q) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr ⟨lt,rfl⟩))))⟩
  have read14 : loadWord p m14 (peerAddr c.state c.q) = c.q.header (row c.q) := by
    exact readHeader e lt ((spillChange e).same mem)
  let m15 := advanceRegister c.base 14 m14 .x15 (c.q.header (row c.q))
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=(peerAddr c.state c.q)) (a:=peerAddr c.state c.q) (word:=c.q.header (row c.q)) e
    (.Regidx 15) (.Regidx 15) 0 .x15 id rfl ok14 (alignRead e ok14) (BitVec.add_zero _)
    (reg15 _ _ ((prepare_read (by decide)).trans ptr14))
    read14 put15 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (peerAddr c.state c.q,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x15).map (fun y => (y + (0#64),8))) = _
    rw [ptr14]; simp
  have src15 : m15.regs.get? .x13 = some (c.q.handle) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have ex15 := Slot.RISCV64.execute_srli (prepared c.base 15 m15) _ (.Regidx 13) (.Regidx 13) (c.q.handle)
    (reg13 _ _ ((prepare_read (by decide)).trans src15)) (put13 _ _)
  let m16 := advanceRegister c.base 15 m15 .x13 ((c.q.handle) >>> 32)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x13 ((c.q.handle) >>> 32) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have ex16 := Observed.RISCV64.execute_addi (prepared c.base 16 m16) _ (.Regidx 0) (.Regidx 16) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 16 m16) = .ok 0#64 _ from rfl) (put16 _ _)
  let m17 := advanceRegister c.base 16 m16 .x16 (1#64)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x16 (1#64) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have src17 : m17.regs.get? .x16 = some (1#64) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have ex17 := Slot.RISCV64.execute_slli (prepared c.base 17 m17) _ (.Regidx 16) (.Regidx 16) (1#64)
    (reg16 _ _ ((prepare_read (by decide)).trans src17)) (put16 _ _)
  let m18 := advanceRegister c.base 17 m17 .x16 ((1#64) <<< 32)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x16 ((1#64) <<< 32) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have lhs18 : m18.regs.get? .x13 = some (c.q.handle >>> 32) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have rhs18 : m18.regs.get? .x16 = some ((1#64 <<< 32)) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have ex18 := Observed.RISCV64.execute_add (prepared c.base 18 m18) _ (.Regidx 16) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs18)) (reg16 _ _ ((prepare_read (by decide)).trans rhs18)) (put13 _ _)
  let m19 := advanceRegister c.base 18 m18 .x13 (expected c.q)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x13 (expected c.q) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have bl : m19.regs.get? .x15 = some (c.q.header (row c.q)) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  have br : m19.regs.get? .x13 = some (expected c.q) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  let m20 := go c.base 19 36 m19 (c.q.header (row c.q) ≠ expected c.q)
  obtain ⟨h19,l20⟩ := l19.choose (j:=36) (k:=20) e rfl (c.q.header (row c.q) ≠ expected c.q) (branch19 e l19 bl br)
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have a10 : Ready s m10 := armed.advance _ _ _ _ rfl
  have a11 : Ready s m11 := a10.advance _ _ _ _ rfl
  have a12 : Ready s m12 := a11.advance _ _ _ _ rfl
  have a13 : Ready s m13 := a12.advance _ _ _ _ rfl
  have a14 : Ready s m14 := a13.advance _ _ _ _ rfl
  have a15 : Ready s m15 := a14.advance _ _ _ _ rfl
  have a16 : Ready s m16 := a15.advance _ _ _ _ rfl
  have a17 : Ready s m17 := a16.advance _ _ _ _ rfl
  have a18 : Ready s m18 := a17.advance _ _ _ _ rfl
  have a19 : Ready s m19 := a18.advance _ _ _ _ rfl
  have a20 : Ready s m20 := a19.test _ _ _ _
  refine ⟨m20,r9 (r10 (r11 (r12 (r13 (r14 (r15 (r16 (r17 (r18 (r19 (.done _))))))))))),l20,a20,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  · simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  · simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]
  · simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,hh,ix,peerAddr,expected,BitVec.add_zero]

end Libp2p.OnPartialScore.RISCV64
