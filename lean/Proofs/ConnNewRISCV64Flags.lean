import Proofs.ConnNewRISCV64Lookup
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



theorem testSlot (e : Boundary c p s) (l14 : Live c p s t 14)
    (mem : t.mem = (checked c p s).mem) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, SegmentAt c t (test c) u ∧ Live c p s u (if slot c.q = 0#64 then 58 else 17) ∧
      u.mem = (checked c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x13 = some (slot c.q) := by
  let m14 := t
  have delta := (slotRest e).same mem
  have ptr14 : m14.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m14,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp]
  have ok14 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  have read14 : loadWord p m14 (c.frame+32) = c.actions := by
    exact keep32 e delta
  let m15 := advanceRegister c.base 14 m14 .x12 (c.actions)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.frame) (a:=c.frame+32) (word:=c.actions) e
    (.Regidx 2) (.Regidx 12) 32 .x12 id rfl ok14 (alignRead e ok14) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr14))
    read14 put12 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.frame+32,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr14]; rfl
  have ptr15 : m15.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp]
  have ok15 : c.readable (c.actions) 8 := ⟨rfl,.inl (outputW c)⟩
  have read15 : loadWord p m15 (c.actions) = slot c.q := by
    rw [sameRead p (show m15.mem = (checked c p s).mem from mem)]; exact checkedValue e
  let m16 := advanceRegister c.base 15 m15 .x13 (slot c.q)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.actions) (a:=c.actions) (word:=slot c.q) e
    (.Regidx 12) (.Regidx 13) 0 .x13 id rfl ok15 (alignRead e ok15) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr15))
    read15 put13 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.actions,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr15]; simp
  have branchVal16 : m16.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp]
  let m17 := go c.base 16 58 m16 (slot c.q = 0#64)
  obtain ⟨h16,l17⟩ := l16.choose (j:=58) (k:=17) e rfl (slot c.q = 0#64)
    (branch16 e l16 branchVal16)
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  refine ⟨m17,r14 (r15 (r16 (.done _))),l17,(go_mem _ _ _ _ _).trans mem,?_,?_⟩
  all_goals simp (disch := decide) only [go_other,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp]

theorem testFlags (e : Boundary c p s) (l17 : Live c p s t 17)
    (mem : t.mem = (checked c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (row : t.regs.get? .x13 = some (slot c.q)) :
    ∃ u, SegmentAt c t (flags c) u ∧ Live c p s u (if quic c.q ≠ 0#64 then 43 else 22) ∧
      u.mem = (checked c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧
      u.regs.get? .x13 = some (slot c.q) := by
  let m17 := t
  have delta := (slotRest e).same mem
  have f := readArg e delta 0 (by decide)
  simp [word,e.inputs.flags] at f
  have ptr17 : m17.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,row]
  have ok17 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  have read17 : loadWord p m17 (c.frame+16) = c.state := by
    exact keep16 e delta
  let m18 := advanceRegister c.base 17 m17 .x10 (c.state)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok17 (alignRead e ok17) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr17))
    read17 put10 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.frame+16,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr17]; rfl
  have ptr18 : m18.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,row]
  have ok18 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  have read18 : loadWord p m18 (c.frame+24) = c.request := by
    exact keep24 e delta
  let m19 := advanceRegister c.base 18 m18 .x11 (c.request)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok18 (alignRead e ok18) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr18))
    read18 put11 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.frame+24,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr18]; rfl
  have ptr19 : m19.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,row]
  have ok19 : c.readable (c.request) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read19 : loadWord p m19 (c.request) = c.q.flags := by
    exact f
  let m20 := advanceRegister c.base 19 m19 .x14 (c.q.flags)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.request) (a:=c.request) (word:=c.q.flags) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok19 (alignRead e ok19) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr19))
    read19 put14 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.request,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr19]; simp
  have src20 : m20.regs.get? .x14 = some c.q.flags := by
    simp (disch := decide) only [m20,m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,row]
  have ex20 := ShellSize.RISCV64.execute_andi (prepared c.base 20 m20) _ (.Regidx 14) (.Regidx 14) 1024 _
    (reg14 _ _ ((prepare_read (by decide)).trans src20)) (put14 _ _)
  let m21 := advanceRegister c.base 20 m20 .x14 (quic c.q)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x14 (quic c.q) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have branchVal21 : m21.regs.get? .x14 = some (quic c.q) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,row]
  let m22 := go c.base 21 43 m21 (quic c.q ≠ 0#64)
  obtain ⟨h21,l22⟩ := l21.choose (j:=43) (k:=22) e rfl (quic c.q ≠ 0#64)
    (branch21 e l21 branchVal21)
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  refine ⟨m22,r17 (r18 (r19 (r20 (r21 (.done _))))),l22,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [go_other,m22,m21,m20,m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,row]

end Libp2p.ConnNew.RISCV64
