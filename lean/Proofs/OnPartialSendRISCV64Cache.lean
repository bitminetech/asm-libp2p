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



theorem cache (e : Boundary c p s) (l26 : Live c p s t 26) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request)
    (ix : t.regs.get? .x14 = some (peer c.q)) (sl : t.regs.get? .x15 = some (slotOffset c.q)) :
    ∃ u, Segment c.base c.caller t (cachePath c) u ∧
      Live c p s u (if msg c.q = 0#64 then 51 else 30) ∧
      u.mem = (cached c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request := by
  let m26 := t
  have ptr26 : m26.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,BitVec.add_zero] <;> rfl
  have val26 : m26.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,BitVec.add_zero] <;> rfl
  let m27 := storeAdvanced p c.base 26 m26 (c.frame+40) (peer c.q)
  obtain ⟨h26,l27⟩ := l26.store (j:=27) (word:=peer c.q) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 14) (.Regidx 2) 40 rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr26))
    (reg14 _ _ ((prepare_read (by decide)).trans val26)) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+40,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr26]; rfl
  have ptr27 : m27.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,BitVec.add_zero] <;> rfl
  have val27 : m27.regs.get? .x15 = some (slotOffset c.q) := by
    simp (disch := decide) only [m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,BitVec.add_zero] <;> rfl
  let m28 := storeAdvanced p c.base 27 m27 (c.frame+56) (slotOffset c.q)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (word:=slotOffset c.q) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 15) (.Regidx 2) 56 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr27))
    (reg15 _ _ ((prepare_read (by decide)).trans val27)) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+56,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr27]; rfl
  have mm : m28.mem = (cached c p s).mem :=
    storeEq (storeEq mem (c.frame+40) (peer c.q) p) (c.frame+56) (slotOffset c.q) p
  have same : Delta p c.owned s m28 := (ownedChange e (rest (cacheTail e))).same mm
  have ptr28 : m28.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,BitVec.add_zero] <;> rfl
  have ok28 : c.readable (c.request+280) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read28 : loadWord p m28 (c.request+280) = msg c.q := by
    exact (requestAt e same 280 (by decide)).trans e.inputs.message
  let m29 := advanceRegister c.base 28 m28 .x13 (msg c.q)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.request) (a:=c.request+280) (word:=msg c.q) e
    (.Regidx 11) (.Regidx 13) 280 .x13 id rfl ok28 (alignRead e ok28) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr28))
    read28 put13 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.request+280,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x11).map (fun y => (y + (280#64),8))) = _
    rw [ptr28]; rfl
  have bl : m29.regs.get? .x13 = some (msg c.q) := by
    simp (disch := decide) only [m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,BitVec.add_zero] <;> rfl
  let m30 := go c.base 29 51 m29 (msg c.q = 0#64)
  obtain ⟨h29,l30⟩ := l29.choose (j:=51) (k:=30) e rfl (msg c.q = 0#64) (branch29 e l29 bl)
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  refine ⟨m30,r26 (r27 (r28 (r29 (.done _)))),l30,(go_mem _ _ _ _ _).trans mm,?_,?_,?_⟩
  · simp (disch := decide) only [m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,ix,sl,BitVec.add_zero] <;> rfl

end Libp2p.OnPartialSend.RISCV64
