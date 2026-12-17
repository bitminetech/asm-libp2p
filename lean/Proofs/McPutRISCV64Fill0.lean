import Proofs.McPutRISCV64Words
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
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem rowZero (c : Call) : c.writable c.row := by
  simpa [word] using rowWord c 0 (by decide) (by unfold stride;omega)

theorem writeFirst (e : Boundary c p s) (h : Post c p s t) (v : Word) :
    Post c p s (storeWord p t c.row v) := by
  simpa [word] using Post.write e h 0 (by decide) (by unfold stride;omega) v

def firstWordsPath (c : Call) : List Observation := [event c.base 20 (some (c.request+72,8)),
  event c.base 21 (some (c.row,8)),
  event c.base 22 (some (c.request+80,8)),
  event c.base 23 (some (c.row+8,8)),
  event c.base 24 (some (c.request+88,8)),
  event c.base 25 (some (c.row+16,8)),
  event c.base 26 (some (c.request+96,8)),
  event c.base 27 (some (c.row+24,8))]

theorem firstWords (e : Boundary c p s) (l : Live c p s t 20) (mem : t.mem = (indexed c p s).mem)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x13 : t.regs.get? .x13 = some (word c.q.head))
    (x14 : t.regs.get? .x14 = some (c.row)) :
    ∃ u, SegmentAt c t (firstWordsPath c) u ∧ Live c p s u 28 ∧ u.mem = (first c p s).mem ∧
      Post c p s u ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (word c.q.head) ∧
      u.regs.get? .x14 = some (c.row) := by
  let m20 := t
  have l20 := l
  have ptr20 : m20.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok20 : c.readable (c.request+72) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨72,by decide,by decide,rfl⟩)))⟩
  have read20 : loadWord p m20 (c.request+72) = word c.q.length := by
    have h := requestAt e (ownedChange e post.delta) 72 (by decide)
    exact h.trans e.inputs.length
  let m21 := advanceRegister c.base 20 m20 .x15 (word c.q.length)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=(c.request)) (a:=c.request+72) (word:=word c.q.length) e
    (.Regidx 11) (.Regidx 15) 72 .x15 id rfl ok20 (alignRead e ok20) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr20))
    read20 put15 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.request+72,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x11).map (fun y => (y + (72#64),8))) = _
    rw [ptr20]; rfl
  have ptr21 : m21.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val21 : m21.regs.get? .x15 = some (word c.q.length) := by
    simp (disch := decide) only [m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m22 := storeAdvanced p c.base 21 m21 (c.row) (word c.q.length)
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (word:=word c.q.length) (ptr:=c.row) (a:=c.row) e
    (.Regidx 15) (.Regidx 14) 0 rfl (rowZero c) (alignWrite e (rowZero c)) (BitVec.add_zero _)
    (reg14 _ _ ((prepare_read (by decide)).trans ptr21))
    (reg15 _ _ ((prepare_read (by decide)).trans val21)) rfl
  have r21 : Recorded c (event c.base 21 (some (c.row,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x14).map (fun y => (y + (0#64),8))) = _
    rw [ptr21]; simp
  have post22 : Post c p s m22 := (writeFirst e post (word c.q.length)).same rfl
  have mem22 : m22.mem = (storeWord p (indexed c p s) (c.row) (word c.q.length)).mem := storeEq mem (c.row) (word c.q.length) p
  have ptr22 : m22.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok22 : c.readable (c.request+80) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨80,by decide,by decide,rfl⟩)))⟩
  have read22 : loadWord p m22 (c.request+80) = c.q.id0 := by
    have h := requestAt e (ownedChange e post22.delta) 80 (by decide)
    exact h.trans e.inputs.id0
  let m23 := advanceRegister c.base 22 m22 .x15 (c.q.id0)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=(c.request)) (a:=c.request+80) (word:=c.q.id0) e
    (.Regidx 11) (.Regidx 15) 80 .x15 id rfl ok22 (alignRead e ok22) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr22))
    read22 put15 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.request+80,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x11).map (fun y => (y + (80#64),8))) = _
    rw [ptr22]; rfl
  have ptr23 : m23.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val23 : m23.regs.get? .x15 = some (c.q.id0) := by
    simp (disch := decide) only [m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m24 := storeAdvanced p c.base 23 m23 (c.row+8) (c.q.id0)
  obtain ⟨h23,l24⟩ := l23.store (j:=24) (word:=c.q.id0) (ptr:=c.row) (a:=c.row+8) e
    (.Regidx 15) (.Regidx 14) 8 rfl (rowWord c 8 (by decide) (by unfold stride;omega)) (alignWrite e (rowWord c 8 (by decide) (by unfold stride;omega))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr23))
    (reg15 _ _ ((prepare_read (by decide)).trans val23)) rfl
  have r23 : Recorded c (event c.base 23 (some (c.row+8,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x14).map (fun y => (y + (8#64),8))) = _
    rw [ptr23]; rfl
  have post24 : Post c p s m24 := (Post.write e post22 8 (by decide) (by unfold stride;omega) (c.q.id0)).same rfl
  have mem24 : m24.mem = (storeWord p (storeWord p (indexed c p s) (c.row) (word c.q.length)) (c.row+8) (c.q.id0)).mem := storeEq mem22 (c.row+8) (c.q.id0) p
  have ptr24 : m24.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok24 : c.readable (c.request+88) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨88,by decide,by decide,rfl⟩)))⟩
  have read24 : loadWord p m24 (c.request+88) = c.q.id1 := by
    have h := requestAt e (ownedChange e post24.delta) 88 (by decide)
    exact h.trans e.inputs.id1
  let m25 := advanceRegister c.base 24 m24 .x15 (c.q.id1)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=(c.request)) (a:=c.request+88) (word:=c.q.id1) e
    (.Regidx 11) (.Regidx 15) 88 .x15 id rfl ok24 (alignRead e ok24) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr24))
    read24 put15 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.request+88,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x11).map (fun y => (y + (88#64),8))) = _
    rw [ptr24]; rfl
  have ptr25 : m25.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val25 : m25.regs.get? .x15 = some (c.q.id1) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m26 := storeAdvanced p c.base 25 m25 (c.row+16) (c.q.id1)
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (word:=c.q.id1) (ptr:=c.row) (a:=c.row+16) e
    (.Regidx 15) (.Regidx 14) 16 rfl (rowWord c 16 (by decide) (by unfold stride;omega)) (alignWrite e (rowWord c 16 (by decide) (by unfold stride;omega))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr25))
    (reg15 _ _ ((prepare_read (by decide)).trans val25)) rfl
  have r25 : Recorded c (event c.base 25 (some (c.row+16,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x14).map (fun y => (y + (16#64),8))) = _
    rw [ptr25]; rfl
  have post26 : Post c p s m26 := (Post.write e post24 16 (by decide) (by unfold stride;omega) (c.q.id1)).same rfl
  have mem26 : m26.mem = (storeWord p (storeWord p (storeWord p (indexed c p s) (c.row) (word c.q.length)) (c.row+8) (c.q.id0)) (c.row+16) (c.q.id1)).mem := storeEq mem24 (c.row+16) (c.q.id1) p
  have ptr26 : m26.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok26 : c.readable (c.request+96) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨96,by decide,by decide,rfl⟩)))⟩
  have read26 : loadWord p m26 (c.request+96) = c.q.id2 := by
    have h := requestAt e (ownedChange e post26.delta) 96 (by decide)
    exact h.trans e.inputs.id2
  let m27 := advanceRegister c.base 26 m26 .x15 (c.q.id2)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=(c.request)) (a:=c.request+96) (word:=c.q.id2) e
    (.Regidx 11) (.Regidx 15) 96 .x15 id rfl ok26 (alignRead e ok26) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr26))
    read26 put15 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.request+96,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x11).map (fun y => (y + (96#64),8))) = _
    rw [ptr26]; rfl
  have ptr27 : m27.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val27 : m27.regs.get? .x15 = some (c.q.id2) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m28 := storeAdvanced p c.base 27 m27 (c.row+24) (c.q.id2)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (word:=c.q.id2) (ptr:=c.row) (a:=c.row+24) e
    (.Regidx 15) (.Regidx 14) 24 rfl (rowWord c 24 (by decide) (by unfold stride;omega)) (alignWrite e (rowWord c 24 (by decide) (by unfold stride;omega))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr27))
    (reg15 _ _ ((prepare_read (by decide)).trans val27)) rfl
  have r27 : Recorded c (event c.base 27 (some (c.row+24,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x14).map (fun y => (y + (24#64),8))) = _
    rw [ptr27]; rfl
  have post28 : Post c p s m28 := (Post.write e post26 24 (by decide) (by unfold stride;omega) (c.q.id2)).same rfl
  have mem28 : m28.mem = (storeWord p (storeWord p (storeWord p (storeWord p (indexed c p s) (c.row) (word c.q.length)) (c.row+8) (c.q.id0)) (c.row+16) (c.q.id1)) (c.row+24) (c.q.id2)).mem := storeEq mem26 (c.row+24) (c.q.id2) p
  refine ⟨m28,r20 (r21 (r22 (r23 (r24 (r25 (r26 (r27 (.done _)))))))),l28,mem28,post28,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]


end Libp2p.McPut.RISCV64
