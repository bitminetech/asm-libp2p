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


def lastWordsPath (c : Call) : List Observation := [event c.base 28 (some (c.request+104,8)),
  event c.base 29 (some (c.row+32,8)),
  event c.base 30 (some (c.request+112,8)),
  event c.base 31 (some (c.row+40,8)),
  event c.base 32 (some (c.request+120,8)),
  event c.base 33 (some (c.row+48,8)),
  event c.base 34 (some (c.request+128,8)),
  event c.base 35 (some (c.row+56,8))]

theorem lastWords (e : Boundary c p s) (l : Live c p s t 28) (mem : t.mem = (first c p s).mem)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x13 : t.regs.get? .x13 = some (word c.q.head))
    (x14 : t.regs.get? .x14 = some (c.row)) :
    ∃ u, SegmentAt c t (lastWordsPath c) u ∧ Live c p s u 36 ∧ u.mem = (second c p s).mem ∧
      Post c p s u ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (word c.q.head) ∧
      u.regs.get? .x14 = some (c.row) := by
  let m28 := t
  have l28 := l
  have ptr28 : m28.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok28 : c.readable (c.request+104) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨104,by decide,by decide,rfl⟩)))⟩
  have read28 : loadWord p m28 (c.request+104) = c.q.id3 := by
    have h := requestAt e (ownedChange e post.delta) 104 (by decide)
    exact h.trans e.inputs.id3
  let m29 := advanceRegister c.base 28 m28 .x15 (c.q.id3)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=(c.request)) (a:=c.request+104) (word:=c.q.id3) e
    (.Regidx 11) (.Regidx 15) 104 .x15 id rfl ok28 (alignRead e ok28) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr28))
    read28 put15 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.request+104,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x11).map (fun y => (y + (104#64),8))) = _
    rw [ptr28]; rfl
  have ptr29 : m29.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val29 : m29.regs.get? .x15 = some (c.q.id3) := by
    simp (disch := decide) only [m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m30 := storeAdvanced p c.base 29 m29 (c.row+32) (c.q.id3)
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (word:=c.q.id3) (ptr:=c.row) (a:=c.row+32) e
    (.Regidx 15) (.Regidx 14) 32 rfl (rowWord c 32 (by decide) (by unfold stride;omega)) (alignWrite e (rowWord c 32 (by decide) (by unfold stride;omega))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr29))
    (reg15 _ _ ((prepare_read (by decide)).trans val29)) rfl
  have r29 : Recorded c (event c.base 29 (some (c.row+32,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x14).map (fun y => (y + (32#64),8))) = _
    rw [ptr29]; rfl
  have post30 : Post c p s m30 := (Post.write e post 32 (by decide) (by unfold stride;omega) (c.q.id3)).same rfl
  have mem30 : m30.mem = (storeWord p (first c p s) (c.row+32) (c.q.id3)).mem := storeEq mem (c.row+32) (c.q.id3) p
  have ptr30 : m30.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok30 : c.readable (c.request+112) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨112,by decide,by decide,rfl⟩)))⟩
  have read30 : loadWord p m30 (c.request+112) = c.q.topic := by
    have h := requestAt e (ownedChange e post30.delta) 112 (by decide)
    exact h.trans e.inputs.topic
  let m31 := advanceRegister c.base 30 m30 .x15 (c.q.topic)
  obtain ⟨h30,l31⟩ := l30.load (j:=31) (ptr:=(c.request)) (a:=c.request+112) (word:=c.q.topic) e
    (.Regidx 11) (.Regidx 15) 112 .x15 id rfl ok30 (alignRead e ok30) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr30))
    read30 put15 rfl (by decide) rfl
  have r30 : Recorded c (event c.base 30 (some (c.request+112,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x11).map (fun y => (y + (112#64),8))) = _
    rw [ptr30]; rfl
  have ptr31 : m31.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val31 : m31.regs.get? .x15 = some (c.q.topic) := by
    simp (disch := decide) only [m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m32 := storeAdvanced p c.base 31 m31 (c.row+40) (c.q.topic)
  obtain ⟨h31,l32⟩ := l31.store (j:=32) (word:=c.q.topic) (ptr:=c.row) (a:=c.row+40) e
    (.Regidx 15) (.Regidx 14) 40 rfl (rowWord c 40 (by decide) (by unfold stride;omega)) (alignWrite e (rowWord c 40 (by decide) (by unfold stride;omega))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr31))
    (reg15 _ _ ((prepare_read (by decide)).trans val31)) rfl
  have r31 : Recorded c (event c.base 31 (some (c.row+40,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x14).map (fun y => (y + (40#64),8))) = _
    rw [ptr31]; rfl
  have post32 : Post c p s m32 := (Post.write e post30 40 (by decide) (by unfold stride;omega) (c.q.topic)).same rfl
  have mem32 : m32.mem = (storeWord p (storeWord p (first c p s) (c.row+32) (c.q.id3)) (c.row+40) (c.q.topic)).mem := storeEq mem30 (c.row+40) (c.q.topic) p
  have ptr32 : m32.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok32 : c.readable (c.request+120) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨120,by decide,by decide,rfl⟩)))⟩
  have read32 : loadWord p m32 (c.request+120) = c.q.payload := by
    have h := requestAt e (ownedChange e post32.delta) 120 (by decide)
    exact h.trans e.inputs.data
  let m33 := advanceRegister c.base 32 m32 .x15 (c.q.payload)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=(c.request)) (a:=c.request+120) (word:=c.q.payload) e
    (.Regidx 11) (.Regidx 15) 120 .x15 id rfl ok32 (alignRead e ok32) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr32))
    read32 put15 rfl (by decide) rfl
  have r32 : Recorded c (event c.base 32 (some (c.request+120,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x11).map (fun y => (y + (120#64),8))) = _
    rw [ptr32]; rfl
  have ptr33 : m33.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val33 : m33.regs.get? .x15 = some (c.q.payload) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m34 := storeAdvanced p c.base 33 m33 (c.row+48) (c.q.payload)
  obtain ⟨h33,l34⟩ := l33.store (j:=34) (word:=c.q.payload) (ptr:=c.row) (a:=c.row+48) e
    (.Regidx 15) (.Regidx 14) 48 rfl (rowWord c 48 (by decide) (by unfold stride;omega)) (alignWrite e (rowWord c 48 (by decide) (by unfold stride;omega))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr33))
    (reg15 _ _ ((prepare_read (by decide)).trans val33)) rfl
  have r33 : Recorded c (event c.base 33 (some (c.row+48,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x14).map (fun y => (y + (48#64),8))) = _
    rw [ptr33]; rfl
  have post34 : Post c p s m34 := (Post.write e post32 48 (by decide) (by unfold stride;omega) (c.q.payload)).same rfl
  have mem34 : m34.mem = (storeWord p (storeWord p (storeWord p (first c p s) (c.row+32) (c.q.id3)) (c.row+40) (c.q.topic)) (c.row+48) (c.q.payload)).mem := storeEq mem32 (c.row+48) (c.q.payload) p
  have ptr34 : m34.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok34 : c.readable (c.request+128) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨128,by decide,by decide,rfl⟩)))⟩
  have read34 : loadWord p m34 (c.request+128) = c.q.dataLength := by
    have h := requestAt e (ownedChange e post34.delta) 128 (by decide)
    exact h.trans e.inputs.dataLength
  let m35 := advanceRegister c.base 34 m34 .x15 (c.q.dataLength)
  obtain ⟨h34,l35⟩ := l34.load (j:=35) (ptr:=(c.request)) (a:=c.request+128) (word:=c.q.dataLength) e
    (.Regidx 11) (.Regidx 15) 128 .x15 id rfl ok34 (alignRead e ok34) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr34))
    read34 put15 rfl (by decide) rfl
  have r34 : Recorded c (event c.base 34 (some (c.request+128,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x11).map (fun y => (y + (128#64),8))) = _
    rw [ptr34]; rfl
  have ptr35 : m35.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val35 : m35.regs.get? .x15 = some (c.q.dataLength) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m36 := storeAdvanced p c.base 35 m35 (c.row+56) (c.q.dataLength)
  obtain ⟨h35,l36⟩ := l35.store (j:=36) (word:=c.q.dataLength) (ptr:=c.row) (a:=c.row+56) e
    (.Regidx 15) (.Regidx 14) 56 rfl (rowWord c 56 (by decide) (by unfold stride;omega)) (alignWrite e (rowWord c 56 (by decide) (by unfold stride;omega))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr35))
    (reg15 _ _ ((prepare_read (by decide)).trans val35)) rfl
  have r35 : Recorded c (event c.base 35 (some (c.row+56,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x14).map (fun y => (y + (56#64),8))) = _
    rw [ptr35]; rfl
  have post36 : Post c p s m36 := (Post.write e post34 56 (by decide) (by unfold stride;omega) (c.q.dataLength)).same rfl
  have mem36 : m36.mem = (storeWord p (storeWord p (storeWord p (storeWord p (first c p s) (c.row+32) (c.q.id3)) (c.row+40) (c.q.topic)) (c.row+48) (c.q.payload)) (c.row+56) (c.q.dataLength)).mem := storeEq mem34 (c.row+56) (c.q.dataLength) p
  refine ⟨m36,r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (.done _)))))))),l36,mem36,post36,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]


end Libp2p.McPut.RISCV64
