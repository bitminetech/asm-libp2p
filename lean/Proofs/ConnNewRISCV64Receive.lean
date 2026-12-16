import Proofs.ConnNewRISCV64Reads
noncomputable section
namespace Libp2p.ConnNew.RISCV64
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




theorem receiveHeap (e : Boundary c p s) (l28 : Live c p s t 28)
    (mem : t.mem = (buffer c p (checked c p s)).mem) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, SegmentAt c t (receive c) u ∧ Live c p s u (if rx c.q ≠ 0#64 then 41 else 34) ∧
      u.mem = (buffer c p (checked c p s)).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some c.actions ∧
      u.regs.get? .x13 = some (slot c.q) ∧ u.regs.get? .x14 = some (rx c.q) := by
  let m28 := t
  have delta := (heapRest e).same mem
  have ptr28 : m28.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m28,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp]
  have ok28 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  have read28 : loadWord p m28 (c.frame+16) = c.state := by
    exact keep16 e delta
  let m29 := advanceRegister c.base 28 m28 .x10 (c.state)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok28 (alignRead e ok28) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr28))
    read28 put10 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame+16,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr28]; rfl
  have ptr29 : m29.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m29,m28,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp]
  have ok29 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  have read29 : loadWord p m29 (c.frame+24) = c.request := by
    exact keep24 e delta
  let m30 := advanceRegister c.base 29 m29 .x11 (c.request)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok29 (alignRead e ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr29))
    read29 put11 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+24,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr29]; rfl
  have ptr30 : m30.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp]
  have ok30 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  have read30 : loadWord p m30 (c.frame+32) = c.actions := by
    exact keep32 e delta
  let m31 := advanceRegister c.base 30 m30 .x12 (c.actions)
  obtain ⟨h30,l31⟩ := l30.load (j:=31) (ptr:=c.frame) (a:=c.frame+32) (word:=c.actions) e
    (.Regidx 2) (.Regidx 12) 32 .x12 id rfl ok30 (alignRead e ok30) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr30))
    read30 put12 rfl (by decide) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+32,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr30]; rfl
  have ptr31 : m31.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp]
  have ok31 : c.readable (c.actions) 8 := ⟨rfl,.inl (outputW c)⟩
  have read31 : loadWord p m31 (c.actions) = slot c.q := by
    rw [sameRead p (show m31.mem = (buffer c p (checked c p s)).mem from mem)]; exact heapSlot e
  let m32 := advanceRegister c.base 31 m31 .x13 (slot c.q)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=c.actions) (a:=c.actions) (word:=slot c.q) e
    (.Regidx 12) (.Regidx 13) 0 .x13 id rfl ok31 (alignRead e ok31) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr31))
    read31 put13 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (c.actions,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr31]; simp
  have ptr32 : m32.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp]
  have ok32 : c.readable (c.frame+72) 8 := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))) : c.writable (c.frame+72))⟩
  have read32 : loadWord p m32 (c.frame+72) = rx c.q := by
    rw [sameRead p (show m32.mem = (buffer c p (checked c p s)).mem from mem)]; exact heapValue e
  let m33 := advanceRegister c.base 32 m32 .x14 (rx c.q)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=c.frame) (a:=c.frame+72) (word:=rx c.q) e
    (.Regidx 2) (.Regidx 14) 72 .x14 id rfl ok32 (alignRead e ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr32))
    read32 put14 rfl (by decide) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+72,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr32]; rfl
  have branchVal33 : m33.regs.get? .x14 = some (rx c.q) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp]
  let m34 := go c.base 33 41 m33 (rx c.q ≠ 0#64)
  obtain ⟨h33,l34⟩ := l33.choose (j:=41) (k:=34) e rfl (rx c.q ≠ 0#64)
    (branch33 e l33 branchVal33)
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  refine ⟨m34,r28 (r29 (r30 (r31 (r32 (r33 (.done _)))))),l34,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [go_other,m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp]

end Libp2p.ConnNew.RISCV64
