import Proofs.SeenAddRISCV64Words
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


theorem rowZero (c : Call) : c.writable c.row := by
  simpa [word] using rowWord c 0 (by decide) (by decide)

theorem writeFirst (e : Boundary c p s) (h : Post c p s t) (v : Word) :
    Post c p s (storeWord p t c.row v) := by
  simpa [word] using Post.write e h 0 (by decide) (by decide) v

def firstWordsPath (c : Call) : List Observation := [event c.base 31 (some (c.request+56,8)),
  event c.base 32 (some (c.row,8)),
  event c.base 33 (some (c.request+64,8)),
  event c.base 34 (some (c.row+8,8)),
  event c.base 35 (some (c.request+72,8)),
  event c.base 36 (some (c.row+16,8)),
  event c.base 37 (some (c.request+80,8)),
  event c.base 38 (some (c.row+24,8))]

theorem firstWords (e : Boundary c p s) (l : Live c p s t 31) (mem : t.mem = (reported c p s).mem)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x13 : t.regs.get? .x13 = some (word c.q.head))
    (x14 : t.regs.get? .x14 = some (c.row)) :
    ∃ u, SegmentAt c t (firstWordsPath c) u ∧ Live c p s u 39 ∧ u.mem = (first c p s).mem ∧
      Post c p s u ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (word c.q.head) ∧
      u.regs.get? .x14 = some (c.row) := by
  let m31 := t
  have l31 := l
  have ptr31 : m31.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok31 : c.readable (c.request+56) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨56,by decide,by decide,rfl⟩)))⟩
  have read31 : loadWord p m31 (c.request+56) = word c.q.length := by
    have h := requestAt e (ownedChange e post.delta) 56 (by decide)
    exact h.trans e.inputs.length
  let m32 := advanceRegister c.base 31 m31 .x15 (word c.q.length)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=(c.request)) (a:=c.request+56) (word:=word c.q.length) e
    (.Regidx 11) (.Regidx 15) 56 .x15 id rfl ok31 (alignRead e ok31) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr31))
    read31 put15 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (c.request+56,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x11).map (fun y => (y + (56#64),8))) = _
    rw [ptr31]; rfl
  have ptr32 : m32.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val32 : m32.regs.get? .x15 = some (word c.q.length) := by
    simp (disch := decide) only [m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m33 := storeAdvanced p c.base 32 m32 (c.row) (word c.q.length)
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (word:=word c.q.length) (ptr:=c.row) (a:=c.row) e
    (.Regidx 15) (.Regidx 14) 0 rfl (rowZero c) (alignWrite e (rowZero c)) (BitVec.add_zero _)
    (reg14 _ _ ((prepare_read (by decide)).trans ptr32))
    (reg15 _ _ ((prepare_read (by decide)).trans val32)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.row,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x14).map (fun y => (y + (0#64),8))) = _
    rw [ptr32]; simp
  have post33 : Post c p s m33 := (writeFirst e post (word c.q.length)).same rfl
  have mem33 : m33.mem = (storeWord p (reported c p s) (c.row) (word c.q.length)).mem := storeEq mem (c.row) (word c.q.length) p
  have ptr33 : m33.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok33 : c.readable (c.request+64) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨64,by decide,by decide,rfl⟩)))⟩
  have read33 : loadWord p m33 (c.request+64) = c.q.id0 := by
    have h := requestAt e (ownedChange e post33.delta) 64 (by decide)
    exact h.trans e.inputs.id0
  let m34 := advanceRegister c.base 33 m33 .x15 (c.q.id0)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=(c.request)) (a:=c.request+64) (word:=c.q.id0) e
    (.Regidx 11) (.Regidx 15) 64 .x15 id rfl ok33 (alignRead e ok33) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr33))
    read33 put15 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (c.request+64,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x11).map (fun y => (y + (64#64),8))) = _
    rw [ptr33]; rfl
  have ptr34 : m34.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val34 : m34.regs.get? .x15 = some (c.q.id0) := by
    simp (disch := decide) only [m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m35 := storeAdvanced p c.base 34 m34 (c.row+8) (c.q.id0)
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (word:=c.q.id0) (ptr:=c.row) (a:=c.row+8) e
    (.Regidx 15) (.Regidx 14) 8 rfl (rowWord c 8 (by decide) (by decide)) (alignWrite e (rowWord c 8 (by decide) (by decide))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr34))
    (reg15 _ _ ((prepare_read (by decide)).trans val34)) rfl
  have r34 : Recorded c (event c.base 34 (some (c.row+8,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x14).map (fun y => (y + (8#64),8))) = _
    rw [ptr34]; rfl
  have post35 : Post c p s m35 := (Post.write e post33 8 (by decide) (by decide) (c.q.id0)).same rfl
  have mem35 : m35.mem = (storeWord p (storeWord p (reported c p s) (c.row) (word c.q.length)) (c.row+8) (c.q.id0)).mem := storeEq mem33 (c.row+8) (c.q.id0) p
  have ptr35 : m35.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok35 : c.readable (c.request+72) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨72,by decide,by decide,rfl⟩)))⟩
  have read35 : loadWord p m35 (c.request+72) = c.q.id1 := by
    have h := requestAt e (ownedChange e post35.delta) 72 (by decide)
    exact h.trans e.inputs.id1
  let m36 := advanceRegister c.base 35 m35 .x15 (c.q.id1)
  obtain ⟨h35,l36⟩ := l35.load (j:=36) (ptr:=(c.request)) (a:=c.request+72) (word:=c.q.id1) e
    (.Regidx 11) (.Regidx 15) 72 .x15 id rfl ok35 (alignRead e ok35) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr35))
    read35 put15 rfl (by decide) rfl
  have r35 : Recorded c (event c.base 35 (some (c.request+72,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x11).map (fun y => (y + (72#64),8))) = _
    rw [ptr35]; rfl
  have ptr36 : m36.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val36 : m36.regs.get? .x15 = some (c.q.id1) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m37 := storeAdvanced p c.base 36 m36 (c.row+16) (c.q.id1)
  obtain ⟨h36,l37⟩ := l36.store (j:=37) (word:=c.q.id1) (ptr:=c.row) (a:=c.row+16) e
    (.Regidx 15) (.Regidx 14) 16 rfl (rowWord c 16 (by decide) (by decide)) (alignWrite e (rowWord c 16 (by decide) (by decide))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr36))
    (reg15 _ _ ((prepare_read (by decide)).trans val36)) rfl
  have r36 : Recorded c (event c.base 36 (some (c.row+16,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x14).map (fun y => (y + (16#64),8))) = _
    rw [ptr36]; rfl
  have post37 : Post c p s m37 := (Post.write e post35 16 (by decide) (by decide) (c.q.id1)).same rfl
  have mem37 : m37.mem = (storeWord p (storeWord p (storeWord p (reported c p s) (c.row) (word c.q.length)) (c.row+8) (c.q.id0)) (c.row+16) (c.q.id1)).mem := storeEq mem35 (c.row+16) (c.q.id1) p
  have ptr37 : m37.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok37 : c.readable (c.request+80) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨80,by decide,by decide,rfl⟩)))⟩
  have read37 : loadWord p m37 (c.request+80) = c.q.id2 := by
    have h := requestAt e (ownedChange e post37.delta) 80 (by decide)
    exact h.trans e.inputs.id2
  let m38 := advanceRegister c.base 37 m37 .x15 (c.q.id2)
  obtain ⟨h37,l38⟩ := l37.load (j:=38) (ptr:=(c.request)) (a:=c.request+80) (word:=c.q.id2) e
    (.Regidx 11) (.Regidx 15) 80 .x15 id rfl ok37 (alignRead e ok37) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr37))
    read37 put15 rfl (by decide) rfl
  have r37 : Recorded c (event c.base 37 (some (c.request+80,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x11).map (fun y => (y + (80#64),8))) = _
    rw [ptr37]; rfl
  have ptr38 : m38.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val38 : m38.regs.get? .x15 = some (c.q.id2) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m39 := storeAdvanced p c.base 38 m38 (c.row+24) (c.q.id2)
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (word:=c.q.id2) (ptr:=c.row) (a:=c.row+24) e
    (.Regidx 15) (.Regidx 14) 24 rfl (rowWord c 24 (by decide) (by decide)) (alignWrite e (rowWord c 24 (by decide) (by decide))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr38))
    (reg15 _ _ ((prepare_read (by decide)).trans val38)) rfl
  have r38 : Recorded c (event c.base 38 (some (c.row+24,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x14).map (fun y => (y + (24#64),8))) = _
    rw [ptr38]; rfl
  have post39 : Post c p s m39 := (Post.write e post37 24 (by decide) (by decide) (c.q.id2)).same rfl
  have mem39 : m39.mem = (storeWord p (storeWord p (storeWord p (storeWord p (reported c p s) (c.row) (word c.q.length)) (c.row+8) (c.q.id0)) (c.row+16) (c.q.id1)) (c.row+24) (c.q.id2)).mem := storeEq mem37 (c.row+24) (c.q.id2) p
  refine ⟨m39,r31 (r32 (r33 (r34 (r35 (r36 (r37 (r38 (.done _)))))))),l39,mem39,post39,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m39,m38,m37,m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]


end Libp2p.SeenAdd.RISCV64
