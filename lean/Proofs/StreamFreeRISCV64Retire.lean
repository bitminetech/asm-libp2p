import Proofs.StreamFreeRISCV64Branch
noncomputable section
namespace Libp2p.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem restoreRun (e : Boundary c p s) (l : Live c p s t 13) (mem : t.mem = (released c p s).mem)
    (d : Delta p c.edits (spills c p s) t)
    (x2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, SegmentAt c t (restorePath c) u ∧ Live c p s u (if word (right c.q) = 0 then 34 else 31) ∧
      u.mem = (retired c p s).mem ∧ Delta p c.edits (spills c p s) u ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x12 = some (word (right c.q)) := by
  let m13 := t
  have l13 := l
  have ptr13 : m13.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok13 : c.readable (c.frame+8) 8  := ⟨rfl,.inl (.inr (.inl rfl))⟩
  have read13 : loadWord p m13 (c.frame+8) = c.state := by
    exact keep8 e (d)
  let m14 := advanceRegister c.base 13 m13 .x10 (c.state)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok13 (alignRead e ok13) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr13))
    read13 put10 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.frame+8,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr13]; rfl
  have ptr14 : m14.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok14 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (.inr (.inr (rfl)))⟩
  have read14 : loadWord p m14 (c.frame+16) = c.request := by
    exact keep16 e (d.same (u:=m14) rfl)
  let m15 := advanceRegister c.base 14 m14 .x11 (c.request)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.frame) (a:=c.frame+16) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok14 (alignRead e ok14) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr14))
    read14 put11 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.frame+16,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr14]; rfl
  have ptr15 : m15.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok15 : c.readable (c.request) 8 := ⟨rfl,.inr ⟨0,by decide,by decide,by simp [word]⟩⟩
  have read15 : loadWord p m15 (c.request) = slot c.q := by
    have h := requestAt e ((ownedChange e d).same (u:=m15) rfl) 0 (by decide)
    simp only [word,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact h.trans e.inputs.stream
  let m16 := advanceRegister c.base 15 m15 .x12 (slot c.q)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=(c.request)) (a:=c.request) (word:=slot c.q) e
    (.Regidx 11) (.Regidx 12) 0 .x12 id rfl ok15 (alignRead e ok15) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr15))
    read15 put12 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.request,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr15]; simp
  have lhs16 : m16.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have rhs16 : m16.regs.get? .x12 = some (slot c.q) := by
    simp (disch := decide) only [m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ex16 := Observed.RISCV64.execute_add (prepared c.base 16 m16) _ (.Regidx 12) (.Regidx 10) (.Regidx 12) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs16)) (reg12 _ _ ((prepare_read (by decide)).trans rhs16)) (put12 _ _)
  let m17 := advanceRegister c.base 16 m16 .x12 (c.state + slot c.q)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x12 (c.state + slot c.q) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have ptr17 : m17.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok17 : c.readable (c.request+64) 8 := ⟨rfl,.inr ⟨64,by decide,by decide,rfl⟩⟩
  have read17 : loadWord p m17 (c.request+64) = c.q.reset.flags := by
    have h := requestAt e ((ownedChange e d).same (u:=m17) rfl) 64 (by decide)
    exact h.trans e.inputs.savedFlags
  let m18 := advanceRegister c.base 17 m17 .x13 (c.q.reset.flags)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=(c.request)) (a:=c.request+64) (word:=c.q.reset.flags) e
    (.Regidx 11) (.Regidx 13) 64 .x13 id rfl ok17 (alignRead e ok17) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr17))
    read17 put13 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.request+64,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map (fun y => (y + (64#64),8))) = _
    rw [ptr17]; rfl
  obtain ⟨ok18,fit18⟩ := atState (a:=(c.state+slot c.q)+24) e (c.q.reset.slot+24)
    (by have := e.valid.slotFit; omega) (by have := e.valid.reset.aligned; omega)
    (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
  have ptr18 : m18.regs.get? .x12 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have val18 : m18.regs.get? .x13 = some (c.q.reset.flags) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  let m19 := storeAdvanced p c.base 18 m18 ((c.state+slot c.q)+24) (c.q.reset.flags)
  obtain ⟨h18,l19⟩ := l18.store (j:=19) (word:=c.q.reset.flags) (ptr:=(c.state+slot c.q)) (a:=(c.state+slot c.q)+24) e
    (.Regidx 13) (.Regidx 12) 24 rfl ok18 (alignWrite e ok18) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr18))
    (reg13 _ _ ((prepare_read (by decide)).trans val18)) rfl
  have r18 : Recorded c (event c.base 18 (some ((c.state+slot c.q)+24,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x12).map (fun y => (y + (24#64),8))) = _
    rw [ptr18]; rfl
  have d18 : Delta p c.edits (spills c p s) m19 :=
    (changed e (d.same (u:=m18) rfl) ok18 (c.q.reset.flags) fit18).same rfl
  have ptr19 : m19.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok19 : c.readable (c.request+72) 8 := ⟨rfl,.inr ⟨72,by decide,by decide,rfl⟩⟩
  have read19 : loadWord p m19 (c.request+72) = c.q.tail := by
    have h := requestAt e ((ownedChange e d18).same (u:=m19) rfl) 72 (by decide)
    exact h.trans e.inputs.savedTail
  let m20 := advanceRegister c.base 19 m19 .x13 (c.q.tail)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=(c.request)) (a:=c.request+72) (word:=c.q.tail) e
    (.Regidx 11) (.Regidx 13) 72 .x13 id rfl ok19 (alignRead e ok19) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr19))
    read19 put13 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.request+72,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x11).map (fun y => (y + (72#64),8))) = _
    rw [ptr19]; rfl
  obtain ⟨ok20,fit20⟩ := atState (a:=(c.state+slot c.q)+96) e (c.q.reset.slot+96)
    (by have := e.valid.slotFit; omega) (by have := e.valid.reset.aligned; omega)
    (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
  have ptr20 : m20.regs.get? .x12 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have val20 : m20.regs.get? .x13 = some (c.q.tail) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  let m21 := storeAdvanced p c.base 20 m20 ((c.state+slot c.q)+96) (c.q.tail)
  obtain ⟨h20,l21⟩ := l20.store (j:=21) (word:=c.q.tail) (ptr:=(c.state+slot c.q)) (a:=(c.state+slot c.q)+96) e
    (.Regidx 13) (.Regidx 12) 96 rfl ok20 (alignWrite e ok20) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr20))
    (reg13 _ _ ((prepare_read (by decide)).trans val20)) rfl
  have r20 : Recorded c (event c.base 20 (some ((c.state+slot c.q)+96,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x12).map (fun y => (y + (96#64),8))) = _
    rw [ptr20]; rfl
  have d20 : Delta p c.edits (spills c p s) m21 :=
    (changed e (d18.same (u:=m20) rfl) ok20 (c.q.tail) fit20).same rfl
  have ptr21 : m21.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok21 : c.readable (c.request+80) 8 := ⟨rfl,.inr ⟨80,by decide,by decide,rfl⟩⟩
  have read21 : loadWord p m21 (c.request+80) = c.q.bytes := by
    have h := requestAt e ((ownedChange e d20).same (u:=m21) rfl) 80 (by decide)
    exact h.trans e.inputs.savedBytes
  let m22 := advanceRegister c.base 21 m21 .x13 (c.q.bytes)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=(c.request)) (a:=c.request+80) (word:=c.q.bytes) e
    (.Regidx 11) (.Regidx 13) 80 .x13 id rfl ok21 (alignRead e ok21) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr21))
    read21 put13 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (c.request+80,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x11).map (fun y => (y + (80#64),8))) = _
    rw [ptr21]; rfl
  obtain ⟨ok22,fit22⟩ := atState (a:=(c.state+slot c.q)+104) e (c.q.reset.slot+104)
    (by have := e.valid.slotFit; omega) (by have := e.valid.reset.aligned; omega)
    (by simp only [slot,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
  have ptr22 : m22.regs.get? .x12 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have val22 : m22.regs.get? .x13 = some (c.q.bytes) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  let m23 := storeAdvanced p c.base 22 m22 ((c.state+slot c.q)+104) (c.q.bytes)
  obtain ⟨h22,l23⟩ := l22.store (j:=23) (word:=c.q.bytes) (ptr:=(c.state+slot c.q)) (a:=(c.state+slot c.q)+104) e
    (.Regidx 13) (.Regidx 12) 104 rfl ok22 (alignWrite e ok22) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr22))
    (reg13 _ _ ((prepare_read (by decide)).trans val22)) rfl
  have r22 : Recorded c (event c.base 22 (some ((c.state+slot c.q)+104,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x12).map (fun y => (y + (104#64),8))) = _
    rw [ptr22]; rfl
  have d22 : Delta p c.edits (spills c p s) m23 :=
    (changed e (d20.same (u:=m22) rfl) ok22 (c.q.bytes) fit22).same rfl
  have ptr23 : m23.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok23 : c.readable (c.request+88) 8 := ⟨rfl,.inr ⟨88,by decide,by decide,rfl⟩⟩
  have read23 : loadWord p m23 (c.request+88) = c.q.generation := by
    have h := requestAt e ((ownedChange e d22).same (u:=m23) rfl) 88 (by decide)
    exact h.trans e.inputs.generation
  let m24 := advanceRegister c.base 23 m23 .x13 (c.q.generation)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=(c.request)) (a:=c.request+88) (word:=c.q.generation) e
    (.Regidx 11) (.Regidx 13) 88 .x13 id rfl ok23 (alignRead e ok23) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr23))
    read23 put13 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (c.request+88,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x11).map (fun y => (y + (88#64),8))) = _
    rw [ptr23]; rfl
  obtain ⟨ok24,fit24⟩ := atState (a:=(c.state+slot c.q)) e (c.q.reset.slot)
    (by have := e.valid.slotFit; omega) (by have := e.valid.reset.aligned; omega)
    (rfl)
  have ptr24 : m24.regs.get? .x12 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have val24 : m24.regs.get? .x13 = some (c.q.generation) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  let m25 := storeAdvanced p c.base 24 m24 ((c.state+slot c.q)) (c.q.generation)
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (word:=c.q.generation) (ptr:=(c.state+slot c.q)) (a:=(c.state+slot c.q)) e
    (.Regidx 13) (.Regidx 12) 0 rfl ok24 (alignWrite e ok24) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr24))
    (reg13 _ _ ((prepare_read (by decide)).trans val24)) rfl
  have r24 : Recorded c (event c.base 24 (some ((c.state+slot c.q),8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr24]; simp
  have d24 : Delta p c.edits (spills c p s) m25 :=
    (changed e (d22.same (u:=m24) rfl) ok24 (c.q.generation) fit24).same rfl
  have ptr25 : m25.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok25 : c.readable (c.request+40) 8 := ⟨rfl,.inr ⟨40,by decide,by decide,rfl⟩⟩
  have read25 : loadWord p m25 (c.request+40) = word (left c.q) := by
    have h := requestAt e ((ownedChange e d24).same (u:=m25) rfl) 40 (by decide)
    exact h.trans e.inputs.predecessor
  let m26 := advanceRegister c.base 25 m25 .x12 (word (left c.q))
  obtain ⟨h25,l26⟩ := l25.load (j:=26) (ptr:=(c.request)) (a:=c.request+40) (word:=word (left c.q)) e
    (.Regidx 11) (.Regidx 12) 40 .x12 id rfl ok25 (alignRead e ok25) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr25))
    read25 put12 rfl (by decide) rfl
  have r25 : Recorded c (event c.base 25 (some (c.request+40,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x11).map (fun y => (y + (40#64),8))) = _
    rw [ptr25]; rfl
  have lhs26 : m26.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have rhs26 : m26.regs.get? .x12 = some (word (left c.q)) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ex26 := Observed.RISCV64.execute_add (prepared c.base 26 m26) _ (.Regidx 12) (.Regidx 10) (.Regidx 12) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs26)) (reg12 _ _ ((prepare_read (by decide)).trans rhs26)) (put12 _ _)
  let m27 := advanceRegister c.base 26 m26 .x12 (c.state + word (left c.q))
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x12 (c.state + word (left c.q)) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have ptr27 : m27.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok27 : c.readable (c.request+96) 8 := ⟨rfl,.inr ⟨96,by decide,by decide,rfl⟩⟩
  have read27 : loadWord p m27 (c.request+96) = c.q.next := by
    have h := requestAt e ((ownedChange e d24).same (u:=m27) rfl) 96 (by decide)
    exact h.trans e.inputs.after
  let m28 := advanceRegister c.base 27 m27 .x13 (c.q.next)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=(c.request)) (a:=c.request+96) (word:=c.q.next) e
    (.Regidx 11) (.Regidx 13) 96 .x13 id rfl ok27 (alignRead e ok27) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr27))
    read27 put13 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.request+96,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x11).map (fun y => (y + (96#64),8))) = _
    rw [ptr27]; rfl
  obtain ⟨ok28,fit28⟩ := atState (a:=(c.state+word (left c.q))) e ((left c.q))
    (by have := e.valid.leftFit; omega) (by have := e.valid.alignment; unfold left conn; split <;> omega)
    (rfl)
  have ptr28 : m28.regs.get? .x12 = some (c.state+word (left c.q)) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have val28 : m28.regs.get? .x13 = some (c.q.next) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  let m29 := storeAdvanced p c.base 28 m28 ((c.state+word (left c.q))) (c.q.next)
  obtain ⟨h28,l29⟩ := l28.store (j:=29) (word:=c.q.next) (ptr:=(c.state+word (left c.q))) (a:=(c.state+word (left c.q))) e
    (.Regidx 13) (.Regidx 12) 0 rfl ok28 (alignWrite e ok28) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr28))
    (reg13 _ _ ((prepare_read (by decide)).trans val28)) rfl
  have r28 : Recorded c (event c.base 28 (some ((c.state+word (left c.q)),8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr28]; simp
  have d28 : Delta p c.edits (spills c p s) m29 :=
    (changed e (d24.same (u:=m28) rfl) ok28 (c.q.next) fit28).same rfl
  have ptr29 : m29.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok29 : c.readable (c.request+48) 8 := ⟨rfl,.inr ⟨48,by decide,by decide,rfl⟩⟩
  have read29 : loadWord p m29 (c.request+48) = word (right c.q) := by
    have h := requestAt e ((ownedChange e d28).same (u:=m29) rfl) 48 (by decide)
    exact h.trans e.inputs.successor
  let m30 := advanceRegister c.base 29 m29 .x12 (word (right c.q))
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=(c.request)) (a:=c.request+48) (word:=word (right c.q)) e
    (.Regidx 11) (.Regidx 12) 48 .x12 id rfl ok29 (alignRead e ok29) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr29))
    read29 put12 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.request+48,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x11).map (fun y => (y + (48#64),8))) = _
    rw [ptr29]; rfl
  have bl : m30.regs.get? .x12 = some (word (right c.q)) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  let m31 := go c.base 30 34 m30 (word (right c.q) = 0)
  obtain ⟨h30,l31⟩ := l30.choose (j:=34) (k:=31) e rfl (word (right c.q) = 0) (branch30 e l30 bl)
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  refine ⟨m31,r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (r26 (r27 (r28 (r29 (r30 (.done _)))))))))))))))))),l31,?_,?_,?_,?_,?_,?_⟩
  · rw [show m31 = go _ _ _ _ _ from rfl,go_mem]
    exact storeEq (storeEq (storeEq (storeEq (storeEq (mem) ((c.state+slot c.q)+24) (c.q.reset.flags) p) ((c.state+slot c.q)+96) (c.q.tail) p) ((c.state+slot c.q)+104) (c.q.bytes) p) ((c.state+slot c.q)) (c.q.generation) p) ((c.state+word (left c.q))) (c.q.next) p
  · exact d28.same (go_mem _ _ _ _ _)
  all_goals simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]

end Libp2p.StreamFree.RISCV64
