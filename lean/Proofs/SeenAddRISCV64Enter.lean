import Proofs.SeenAddRISCV64Start
noncomputable section
namespace Libp2p.SeenAdd.RISCV64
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


theorem prepareDrop (e : Boundary c p s) (l : Live c p s t 8) (mem : t.mem = (spills c p s).mem)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request)) :
    ∃ u, SegmentAt c t (dropPath c) u ∧ Stable p s u ∧
      Args c u (c.base+36048) (c.base+60) (c.request+32) ∧
      u.regs.get? .x12 = some (table c.state c.q) ∧ u.regs.get? .x13 = some (c.state+1536) ∧
      u.mem = (spills c p s).mem := by
  let m8 := t
  have l8 := l
  have src8 : m8.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,BitVec.add_zero]
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _ (.Regidx 10) (.Regidx 13) 1536 _
    (reg10 _ _ ((prepare_read (by decide)).trans src8)) (put13 _ _)
  let m9 := advanceRegister c.base 8 m8 .x13 (c.state+1536)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x13 (c.state+1536) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have ptr9 : m9.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,BitVec.add_zero]
  have ok9 : c.readable (c.state+1368) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read9 : loadWord p m9 (c.state+1368) = word c.q.entries := by
    exact (readFixed e 1368 (by decide) (t:=m9) ((spillChange e).same mem)).trans e.inputs.table
  let m10 := advanceRegister c.base 9 m9 .x12 (word c.q.entries)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=(c.state)) (a:=c.state+1368) (word:=word c.q.entries) e
    (.Regidx 10) (.Regidx 12) 1368 .x12 id rfl ok9 (alignRead e ok9) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr9))
    read9 put12 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.state+1368,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x10).map (fun y => (y + (1368#64),8))) = _
    rw [ptr9]; rfl
  have lhs10 : m10.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,BitVec.add_zero]
  have rhs10 : m10.regs.get? .x12 = some (word c.q.entries) := by
    simp (disch := decide) only [m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,BitVec.add_zero]
  have ex10 := Observed.RISCV64.execute_add (prepared c.base 10 m10) _ (.Regidx 12) (.Regidx 10) (.Regidx 12) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs10)) (reg12 _ _ ((prepare_read (by decide)).trans rhs10)) (put12 _ _)
  let m11 := advanceRegister c.base 10 m10 .x12 (c.state + word c.q.entries)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x12 (c.state + word c.q.entries) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have ptr11 : m11.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m11,m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,BitVec.add_zero]
  have ok11 : c.readable (c.request) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨0,by decide,by decide,by simp [word]⟩)))⟩
  have read11 : loadWord p m11 (c.request) = word c.q.index := by
    have h := requestAt e (((spillChange e).widen (Q:=c.owned) (fun _ h => .inl h)).same (u:=m11) mem) 0 (by decide)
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
    simp (disch := decide) only [m12,m11,m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,BitVec.add_zero]
  have rhs12 : m12.regs.get? .x14 = some (word c.q.index) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,BitVec.add_zero]
  have ex12 := Observed.RISCV64.execute_add (prepared c.base 12 m12) _ (.Regidx 14) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs12)) (reg14 _ _ ((prepare_read (by decide)).trans rhs12)) (put10 _ _)
  let m13 := advanceRegister c.base 12 m12 .x10 (c.state + word c.q.index)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x10 (c.state + word c.q.index) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have src13 : m13.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,BitVec.add_zero]
  have ex13 := Observed.RISCV64.execute_addi (prepared c.base 13 m13) _ (.Regidx 11) (.Regidx 11) 32 _
    (reg11 _ _ ((prepare_read (by decide)).trans src13)) (put11 _ _)
  let m14 := advanceRegister c.base 13 m13 .x11 (c.request+32)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x11 (c.request+32) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  let m15 := enterAlloc c.base m14
  obtain ⟨h14,stable⟩ := transferAlloc e l14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  refine ⟨m15,r8 (r9 (r10 (r11 (r12 (r13 (r14 (.done _))))))),stable,⟨read_put _ _ _,?_,?_,?_,?_⟩,?_,?_,mem⟩
  · change (enterAlloc c.base m14).regs.get? .x1 = _
    rw [enterAlloc,read_put_other _ _ _ _ (by decide),read_put,linkAlloc]
  all_goals simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,Call.index,indexBase,table,BitVec.add_zero]

theorem prepareInsert (e : Boundary c p s) (l : Live c p s t 15) (mem : t.mem = (dropped c p s).mem)
    (d : Delta p c.edits (spills c p s) t) (x2 : t.regs.get? .x2 = some c.frame) :
    ∃ u, SegmentAt c t (indexPath c) u ∧ Stable p s u ∧
      Args c u (c.base-608) (c.base+84) (c.request+8) ∧ u.mem = (dropped c p s).mem := by
  let m15 := t
  have l15 := l
  have ptr15 : m15.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok15 : c.readable (c.frame+8) 8  := ⟨rfl,.inl (.inr (.inl rfl))⟩
  have read15 : loadWord p m15 (c.frame+8) = c.state := by
    exact keep8 e (d)
  let m16 := advanceRegister c.base 15 m15 .x10 (c.state)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok15 (alignRead e ok15) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr15))
    read15 put10 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+8,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr15]; rfl
  have ptr16 : m16.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m16,m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok16 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩
  have read16 : loadWord p m16 (c.frame+16) = c.request := by
    exact keep16 e (d.same (u:=m16) rfl)
  let m17 := advanceRegister c.base 16 m16 .x11 (c.request)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+16) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok16 (alignRead e ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr16))
    read16 put11 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+16,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr16]; rfl
  have ptr17 : m17.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m17,m16,m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok17 : c.readable (c.request) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨0,by decide,by decide,by simp [word]⟩)))⟩
  have read17 : loadWord p m17 (c.request) = word c.q.index := by
    have h := requestAt e ((ownedChange e d).same (u:=m17) rfl) 0 (by decide)
    simp only [word,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact h.trans e.inputs.offset
  let m18 := advanceRegister c.base 17 m17 .x14 (word c.q.index)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=(c.request)) (a:=c.request) (word:=word c.q.index) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok17 (alignRead e ok17) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr17))
    read17 put14 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.request,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr17]; simp
  have lhs18 : m18.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m18,m17,m16,m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have rhs18 : m18.regs.get? .x14 = some (word c.q.index) := by
    simp (disch := decide) only [m18,m17,m16,m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ex18 := Observed.RISCV64.execute_add (prepared c.base 18 m18) _ (.Regidx 14) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs18)) (reg14 _ _ ((prepare_read (by decide)).trans rhs18)) (put10 _ _)
  let m19 := advanceRegister c.base 18 m18 .x10 (c.state + word c.q.index)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x10 (c.state + word c.q.index) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have src19 : m19.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ex19 := Observed.RISCV64.execute_addi (prepared c.base 19 m19) _ (.Regidx 11) (.Regidx 11) 8 _
    (reg11 _ _ ((prepare_read (by decide)).trans src19)) (put11 _ _)
  let m20 := advanceRegister c.base 19 m19 .x11 (c.request+8)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x11 (c.request+8) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  let m21 := enterFree c.base m20
  obtain ⟨h20,stable⟩ := transferFree e l20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  refine ⟨m21,r15 (r16 (r17 (r18 (r19 (r20 (.done _)))))),stable,⟨read_put _ _ _,?_,?_,?_,?_⟩,mem⟩
  · change (enterFree c.base m20).regs.get? .x1 = _
    rw [enterFree,read_put_other _ _ _ _ (by decide),read_put,linkFree]
  all_goals simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,Call.index,indexBase,table,BitVec.add_zero]

end Libp2p.SeenAdd.RISCV64
