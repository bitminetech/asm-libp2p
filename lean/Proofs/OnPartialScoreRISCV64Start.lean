import Proofs.OnPartialScoreRISCV64Ready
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



theorem start (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (startPath c) u ∧
      Live c p s u (if c.q.peers.count ≤ index c.q then 36 else 9) ∧
      Ready s u ∧ u.mem = (spills c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧
      u.regs.get? .x13 = some c.q.handle ∧ u.regs.get? .x14 = some (peer c.q) := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-80#12) input
  have adjust : c.stack + (-80#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have sp1 : m1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have val1 : m1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let m2 := storeAdvanced p c.base 1 m1 c.frame c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frame) (a := c.frame) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl (.inl rfl)) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have ptr2 : m2.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,BitVec.add_zero]
  have val2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,BitVec.add_zero]
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+16) (c.state)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (word:=c.state) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 10) (.Regidx 2) 16 rfl (.inl (.inr (.inl rfl)) : c.writable (c.frame+16)) (alignWrite e (.inl (.inr (.inl rfl)) : c.writable (c.frame+16))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr2))
    (reg10 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+16,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr2]; rfl
  have ptr3 : m3.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,BitVec.add_zero]
  have val3 : m3.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,BitVec.add_zero]
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+24) (c.request)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=c.request) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 11) (.Regidx 2) 24 rfl (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24)) (alignWrite e (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg11 _ _ ((prepare_read (by decide)).trans val3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+24,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr3]; rfl
  have spill : Delta p c.localMem.Contains s m4 := (spillChange e).same rfl
  have ptr4 : m4.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,e.statePtr,e.requestPtr,e.stackPtr,peer,BitVec.add_zero]
  have ok4 : c.readable (c.request+272) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read4 : loadWord p m4 (c.request+272) = c.q.handle := by
    exact (requestAt e (spill.widen (fun _ h => .inl h)) 272 (by decide)).trans e.inputs.handle
  let m5 := advanceRegister c.base 4 m4 .x13 (c.q.handle)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=(c.request)) (a:=c.request+272) (word:=c.q.handle) e
    (.Regidx 11) (.Regidx 13) 272 .x13 id rfl ok4 (alignRead e ok4) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr4))
    read4 put13 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.request+272,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x11).map (fun y => (y + (272#64),8))) = _
    rw [ptr4]; rfl
  have src5 : m5.regs.get? .x13 = some (c.q.handle) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,e.statePtr,e.requestPtr,e.stackPtr,peer,BitVec.add_zero]
  have ex5 := Slot.RISCV64.execute_slli (prepared c.base 5 m5) _ (.Regidx 13) (.Regidx 14) (c.q.handle)
    (reg13 _ _ ((prepare_read (by decide)).trans src5)) (put14 _ _)
  let m6 := advanceRegister c.base 5 m5 .x14 ((c.q.handle) <<< 32)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x14 ((c.q.handle) <<< 32) rfl (by decide) rfl ex5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have src6 : m6.regs.get? .x14 = some (c.q.handle <<< 32) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,e.statePtr,e.requestPtr,e.stackPtr,peer,BitVec.add_zero]
  have ex6 := Slot.RISCV64.execute_srli (prepared c.base 6 m6) _ (.Regidx 14) (.Regidx 14) (c.q.handle <<< 32)
    (reg14 _ _ ((prepare_read (by decide)).trans src6)) (put14 _ _)
  let m7 := advanceRegister c.base 6 m6 .x14 ((c.q.handle <<< 32) >>> 32)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x14 ((c.q.handle <<< 32) >>> 32) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have ptr7 : m7.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,e.statePtr,e.requestPtr,e.stackPtr,peer,BitVec.add_zero]
  have ok7 : c.readable (c.state+1336) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read7 : loadWord p m7 (c.state+1336) = word c.q.peers.count := by
    exact (readFixed e 1336 (by decide) (spill.same rfl)).trans e.inputs.count
  let m8 := advanceRegister c.base 7 m7 .x15 (word c.q.peers.count)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=(c.state)) (a:=c.state+1336) (word:=word c.q.peers.count) e
    (.Regidx 10) (.Regidx 15) 1336 .x15 id rfl ok7 (alignRead e ok7) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr7))
    read7 put15 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.state+1336,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x10).map (fun y => (y + (1336#64),8))) = _
    rw [ptr7]; rfl
  have bl : m8.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,e.statePtr,e.requestPtr,e.stackPtr,peer,BitVec.add_zero]
  have br : m8.regs.get? .x15 = some (word c.q.peers.count) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,e.statePtr,e.requestPtr,e.stackPtr,peer,BitVec.add_zero]
  let m9 := go c.base 8 36 m8 ((word c.q.peers.count).toNat ≤ (peer c.q).toNat)
  obtain ⟨h8,l9⟩ := l8.choose (j:=36) (k:=9) e rfl ((word c.q.peers.count).toNat ≤ (peer c.q).toNat) (branch8 e l8 bl br)
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have a1 : Ready s m1 := (show Ready s s from ⟨rfl,e.gprs⟩).advance _ _ _ _ rfl
  have a2 : Ready s m2 := a1.store _ _ _ _ _
  have a3 : Ready s m3 := a2.store _ _ _ _ _
  have a4 : Ready s m4 := a3.store _ _ _ _ _
  have a5 : Ready s m5 := a4.advance _ _ _ _ rfl
  have a6 : Ready s m6 := a5.advance _ _ _ _ rfl
  have a7 : Ready s m7 := a6.advance _ _ _ _ rfl
  have a8 : Ready s m8 := a7.advance _ _ _ _ rfl
  have a9 : Ready s m9 := a8.test _ _ _ _
  have eq : (word c.q.peers.count).toNat = c.q.peers.count :=
    Nat.mod_eq_of_lt (by have := e.valid.peers.countLimit; omega)
  change Live c p s m9 (if (word c.q.peers.count).toNat ≤ (peer c.q).toNat then 36 else 9) at l9
  rw [eq,peerNat] at l9
  refine ⟨m9,r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (.done _))))))))),l9,a9,go_mem _ _ _ _ _,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,e.statePtr,e.requestPtr,e.stackPtr,peer,BitVec.add_zero]
  · simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,e.statePtr,e.requestPtr,e.stackPtr,peer,BitVec.add_zero]
  · simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,e.statePtr,e.requestPtr,e.stackPtr,peer,BitVec.add_zero]
  · simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,e.statePtr,e.requestPtr,e.stackPtr,peer,BitVec.add_zero]
  · simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,e.statePtr,e.requestPtr,e.stackPtr,peer,BitVec.add_zero]

end Libp2p.OnPartialScore.RISCV64
