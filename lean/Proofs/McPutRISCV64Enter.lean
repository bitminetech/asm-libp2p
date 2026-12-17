import Proofs.McPutRISCV64Start
noncomputable section
namespace Libp2p.McPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem prepareDrop (e : Boundary c p s) (l : Live c p s t 7) (mem : t.mem = (spills c p s).mem)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request)) :
    ∃ u, SegmentAt c t (dropPath c) u ∧ Stable p s u ∧
      Args c u (c.base-112) (c.base+36) c.state (c.request+32) ∧
      u.mem = (spills c p s).mem := by
  let m7 := t
  have l7 := l
  have src7 : m7.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,BitVec.add_zero]
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 7 m7) _ (.Regidx 11) (.Regidx 11) 32 _
    (reg11 _ _ ((prepare_read (by decide)).trans src7)) (put11 _ _)
  let m8 := advanceRegister c.base 7 m7 .x11 (c.request+32)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x11 (c.request+32) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  let m9 := enterAlloc c.base m8
  obtain ⟨h8,stable⟩ := transferAlloc e l8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  refine ⟨m9,r7 (r8 (.done _)),stable,⟨read_put _ _ _,?_,?_,?_,?_⟩,mem⟩
  · change (enterAlloc c.base m8).regs.get? .x1 = _
    rw [enterAlloc,read_put_other _ _ _ _ (by decide),read_put,linkAlloc]
  all_goals simp (disch := decide) only [m9,m8,m7,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,Call.index,indexBase,BitVec.add_zero]

theorem prepareInsert (e : Boundary c p s) (l : Live c p s t 9) (mem : t.mem = (dropped c p s).mem)
    (d : Delta p c.edits (spills c p s) t) (x2 : t.regs.get? .x2 = some c.frame) :
    ∃ u, SegmentAt c t (indexPath c) u ∧ Stable p s u ∧
      Args c u (c.base-1584) (c.base+60) c.index (c.request+8) ∧ u.mem = (dropped c p s).mem := by
  let m9 := t
  have l9 := l
  have ptr9 : m9.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok9 : c.readable (c.frame+8) 8  := ⟨rfl,.inl (.inr (.inl rfl))⟩
  have read9 : loadWord p m9 (c.frame+8) = c.state := by
    exact keep8 e (d)
  let m10 := advanceRegister c.base 9 m9 .x10 (c.state)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok9 (alignRead e ok9) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr9))
    read9 put10 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+8,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr9]; rfl
  have ptr10 : m10.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok10 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (.inr (.inr (rfl)))⟩
  have read10 : loadWord p m10 (c.frame+16) = c.request := by
    exact keep16 e (d.same (u:=m10) rfl)
  let m11 := advanceRegister c.base 10 m10 .x11 (c.request)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.frame) (a:=c.frame+16) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok10 (alignRead e ok10) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr10))
    read10 put11 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+16,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr10]; rfl
  have ptr11 : m11.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok11 : c.readable (c.request) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨0,by decide,by decide,by simp [word]⟩)))⟩
  have read11 : loadWord p m11 (c.request) = word c.q.index := by
    have h := requestAt e ((ownedChange e d).same (u:=m11) rfl) 0 (by decide)
    simp only [word,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact h.trans e.inputs.offset
  let m12 := advanceRegister c.base 11 m11 .x14 (word c.q.index)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=(c.request)) (a:=c.request) (word:=word c.q.index) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok11 (alignRead e ok11) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr11))
    read11 put14 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.request,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr11]; simp
  have lhs12 : m12.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have rhs12 : m12.regs.get? .x14 = some (word c.q.index) := by
    simp (disch := decide) only [m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ex12 := Observed.RISCV64.execute_add (prepared c.base 12 m12) _ (.Regidx 14) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs12)) (reg14 _ _ ((prepare_read (by decide)).trans rhs12)) (put10 _ _)
  let m13 := advanceRegister c.base 12 m12 .x10 (c.state + word c.q.index)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x10 (c.state + word c.q.index) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have src13 : m13.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ex13 := Observed.RISCV64.execute_addi (prepared c.base 13 m13) _ (.Regidx 11) (.Regidx 11) 8 _
    (reg11 _ _ ((prepare_read (by decide)).trans src13)) (put11 _ _)
  let m14 := advanceRegister c.base 13 m13 .x11 (c.request+8)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x11 (c.request+8) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  let m15 := enterFree c.base m14
  obtain ⟨h14,stable⟩ := transferFree e l14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  refine ⟨m15,r9 (r10 (r11 (r12 (r13 (r14 (.done _)))))),stable,⟨read_put _ _ _,?_,?_,?_,?_⟩,mem⟩
  · change (enterFree c.base m14).regs.get? .x1 = _
    rw [enterFree,read_put_other _ _ _ _ (by decide),read_put,linkFree]
  all_goals simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,Call.index,indexBase,BitVec.add_zero]

end Libp2p.McPut.RISCV64
