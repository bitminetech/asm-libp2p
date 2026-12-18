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



theorem lookupPeer (e : Boundary c p s) (l7 : Live c p s t 7) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) :
    ∃ u, Segment c.base c.caller t (lookupPath c) u ∧
      Live c p s u (if c.q.peers.count ≤ index c.q then 60 else 12) ∧
      u.mem = (spills c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧
      u.regs.get? .x13 = some c.q.handle ∧ u.regs.get? .x14 = some (peer c.q) := by
  let m7 := t
  have spill : Delta p c.localMem.Contains s m7 := (spillChange e).same mem
  have ptr7 : m7.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,peer,BitVec.add_zero] <;> rfl
  have ok7 : c.readable (c.request+272) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read7 : loadWord p m7 (c.request+272) = c.q.handle := by
    exact (requestAt e (spill.widen (fun _ h => .inl h)) 272 (by decide)).trans e.inputs.handle
  let m8 := advanceRegister c.base 7 m7 .x13 (c.q.handle)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.request) (a:=c.request+272) (word:=c.q.handle) e
    (.Regidx 11) (.Regidx 13) 272 .x13 id rfl ok7 (alignRead e ok7) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr7))
    read7 put13 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.request+272,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x11).map (fun y => (y + (272#64),8))) = _
    rw [ptr7]; rfl
  have src8 : m8.regs.get? .x13 = some (c.q.handle) := by
    simp (disch := decide) only [m8,m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,peer,BitVec.add_zero] <;> rfl
  have ex8 := Slot.RISCV64.execute_slli (prepared c.base 8 m8) _ (.Regidx 13) (.Regidx 14) (c.q.handle)
    (reg13 _ _ ((prepare_read (by decide)).trans src8)) (put14 _ _)
  let m9 := advanceRegister c.base 8 m8 .x14 ((c.q.handle) <<< 32)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x14 ((c.q.handle) <<< 32) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have src9 : m9.regs.get? .x14 = some (c.q.handle <<< 32) := by
    simp (disch := decide) only [m9,m8,m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,peer,BitVec.add_zero] <;> rfl
  have ex9 := Slot.RISCV64.execute_srli (prepared c.base 9 m9) _ (.Regidx 14) (.Regidx 14) (c.q.handle <<< 32)
    (reg14 _ _ ((prepare_read (by decide)).trans src9)) (put14 _ _)
  let m10 := advanceRegister c.base 9 m9 .x14 ((c.q.handle <<< 32) >>> 32)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x14 ((c.q.handle <<< 32) >>> 32) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have ptr10 : m10.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m10,m9,m8,m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,peer,BitVec.add_zero] <;> rfl
  have ok10 : c.readable (c.state+1336) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have read10 : loadWord p m10 (c.state+1336) = word c.q.peers.count := by
    exact (readFixed e 1336 (by decide) (spill.same rfl)).trans e.inputs.count
  let m11 := advanceRegister c.base 10 m10 .x15 (word c.q.peers.count)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.state) (a:=c.state+1336) (word:=word c.q.peers.count) e
    (.Regidx 10) (.Regidx 15) 1336 .x15 id rfl ok10 (alignRead e ok10) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr10))
    read10 put15 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.state+1336,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x10).map (fun y => (y + (1336#64),8))) = _
    rw [ptr10]; rfl
  have bl : m11.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,peer,BitVec.add_zero] <;> rfl
  have br : m11.regs.get? .x15 = some (word c.q.peers.count) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,peer,BitVec.add_zero] <;> rfl
  let m12 := go c.base 11 60 m11 ((word c.q.peers.count).toNat ≤ (peer c.q).toNat)
  obtain ⟨h11,l12⟩ := l11.choose (j:=60) (k:=12) e rfl ((word c.q.peers.count).toNat ≤ (peer c.q).toNat) (branch11 e l11 bl br)
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have eq : (word c.q.peers.count).toNat = c.q.peers.count :=
    Nat.mod_eq_of_lt (by have := e.valid.peers.countLimit; omega)
  change Live c p s m12 (if (word c.q.peers.count).toNat ≤ (peer c.q).toNat then 60 else 12) at l12
  rw [eq,peerNat] at l12
  refine ⟨m12,r7 (r8 (r9 (r10 (r11 (.done _))))),l12,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,peer,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,peer,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,peer,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,peer,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,peer,BitVec.add_zero] <;> rfl

end Libp2p.OnPartialSend.RISCV64
