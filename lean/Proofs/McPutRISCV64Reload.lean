import Proofs.McPutRISCV64Post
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


theorem reload (e : Boundary c p s) (l : Live c p s t 15)
    (mem : t.mem = (indexed c p s).mem) (x2 : t.regs.get? .x2 = some c.frame) :
    ∃ u, SegmentAt c t (reloadPath c) u ∧ Live c p s u 20 ∧ u.mem = (indexed c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (word c.q.head) ∧
      u.regs.get? .x14 = some (c.row) := by
  have d := ((indexedPost e).same mem).delta
  let m15 := t
  have l15 := l
  have ptr15 : m15.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok15 : c.readable (c.frame+8) 8  := ⟨rfl,.inl (.inr (.inl rfl))⟩
  have read15 : loadWord p m15 (c.frame+8) = c.state := by
    exact keep8 e (d.same (u:=m15) rfl)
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
  have ok16 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (.inr (.inr (rfl)))⟩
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
  have ok17 : c.readable (c.request+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨24,by decide,by decide,rfl⟩)))⟩
  have read17 : loadWord p m17 (c.request+24) = word c.q.head := by
    have h := requestAt e ((ownedChange e d).same (u:=m17) rfl) 24 (by decide)
    exact h.trans e.inputs.entry
  let m18 := advanceRegister c.base 17 m17 .x13 (word c.q.head)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=(c.request)) (a:=c.request+24) (word:=word c.q.head) e
    (.Regidx 11) (.Regidx 13) 24 .x13 id rfl ok17 (alignRead e ok17) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr17))
    read17 put13 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.request+24,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr17]; rfl
  have ptr18 : m18.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m18,m17,m16,m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok18 : c.readable (c.request+64) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨64,by decide,by decide,rfl⟩)))⟩
  have read18 : loadWord p m18 (c.request+64) = word (position c.q) := by
    have h := requestAt e ((ownedChange e d).same (u:=m18) rfl) 64 (by decide)
    exact h.trans e.inputs.destination
  let m19 := advanceRegister c.base 18 m18 .x14 (word (position c.q))
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=(c.request)) (a:=c.request+64) (word:=word (position c.q)) e
    (.Regidx 11) (.Regidx 14) 64 .x14 id rfl ok18 (alignRead e ok18) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr18))
    read18 put14 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.request+64,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x11).map (fun y => (y + (64#64),8))) = _
    rw [ptr18]; rfl
  have lhs19 : m19.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have rhs19 : m19.regs.get? .x14 = some (word (position c.q)) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ex19 := Observed.RISCV64.execute_add (prepared c.base 19 m19) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs19)) (reg14 _ _ ((prepare_read (by decide)).trans rhs19)) (put14 _ _)
  let m20 := advanceRegister c.base 19 m19 .x14 (c.state + word (position c.q))
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x14 (c.state + word (position c.q)) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  refine ⟨m20,r15 (r16 (r17 (r18 (r19 (.done _))))),l20,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m20,m19,m18,m17,m16,m15,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,Call.row,row,BitVec.add_zero]

end Libp2p.McPut.RISCV64
