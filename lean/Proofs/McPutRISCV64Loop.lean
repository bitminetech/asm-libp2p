import Proofs.McPutRISCV64Reload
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


def setupPath (c : Call) : List Observation := [event c.base 40 (some (c.request+56,8)),
  event c.base 41,
  event c.base 42]

theorem setup (e : Boundary c p s) (l : Live c p s t 40)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x13 : t.regs.get? .x13 = some (word c.q.head))
    (x14 : t.regs.get? .x14 = some (c.row)) :
    ∃ u, SegmentAt c t (setupPath c) u ∧ Live c p s u 43 ∧ u.mem = t.mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x13 = some (word c.q.head) ∧
      u.regs.get? .x14 = some (cursor c.state c.q 0) ∧
      u.regs.get? .x15 = some (c.row + word (stride c.q)) := by
  let m40 := t
  have l40 := l
  have ptr40 : m40.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok40 : c.readable (c.request+56) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨56,by decide,by decide,rfl⟩)))⟩
  have read40 : loadWord p m40 (c.request+56) = word (stride c.q) := by
    have h := requestAt e (ownedChange e post.delta) 56 (by decide)
    exact h.trans e.inputs.size
  let m41 := advanceRegister c.base 40 m40 .x15 (word (stride c.q))
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=(c.request)) (a:=c.request+56) (word:=word (stride c.q)) e
    (.Regidx 11) (.Regidx 15) 56 .x15 id rfl ok40 (alignRead e ok40) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr40))
    read40 put15 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (c.request+56,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x11).map (fun y => (y + (56#64),8))) = _
    rw [ptr40]; rfl
  have lhs41 : m41.regs.get? .x14 = some (c.row) := by
    simp (disch := decide) only [m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have rhs41 : m41.regs.get? .x15 = some (word (stride c.q)) := by
    simp (disch := decide) only [m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ex41 := Observed.RISCV64.execute_add (prepared c.base 41 m41) _ (.Regidx 15) (.Regidx 14) (.Regidx 15) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs41)) (reg15 _ _ ((prepare_read (by decide)).trans rhs41)) (put15 _ _)
  let m42 := advanceRegister c.base 41 m41 .x15 (c.row + word (stride c.q))
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x15 (c.row + word (stride c.q)) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have src42 : m42.regs.get? .x14 = some (c.row) := by
    simp (disch := decide) only [m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ex42 := Observed.RISCV64.execute_addi (prepared c.base 42 m42) _ (.Regidx 14) (.Regidx 14) 80 _
    (reg14 _ _ ((prepare_read (by decide)).trans src42)) (put14 _ _)
  let m43 := advanceRegister c.base 42 m42 .x14 (c.row+80)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x14 (c.row+80) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  refine ⟨m43,r40 (r41 (r42 (.done _))),l43,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m43,m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,Call.row,cursor,word,BitVec.add_zero] <;> rfl

theorem clearOne (e : Boundary c p s) (n : Nat) (hn : n < c.q.tx)
    (l : Live c p s t 43) (mem : t.mem = (cleared c p s n).mem)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x13 : t.regs.get? .x13 = some (word c.q.head))
    (x14 : t.regs.get? .x14 = some (cursor c.state c.q n))
    (x15 : t.regs.get? .x15 = some (c.row + word (stride c.q))) :
    ∃ u, SegmentAt c t (loopPath c n) u ∧ Live c p s u (if n+1 < c.q.tx then 43 else 46) ∧
      u.mem = (cleared c p s (n+1)).mem ∧ Post c p s u ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x13 = some (word c.q.head) ∧
      u.regs.get? .x14 = some (cursor c.state c.q (n+1)) ∧
      u.regs.get? .x15 = some (c.row + word (stride c.q)) := by
  have ok : c.writable (cursor c.state c.q n) :=
    rowWord c (80+8*n) (by omega) (by unfold stride;omega)
  let m43 := t
  have l43 := l
  have ptr43 : m43.regs.get? .x14 = some (cursor c.state c.q n) := by
    simp (disch := decide) only [m43,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,x14,x15,BitVec.add_zero]
  let m44 := storeAdvanced p c.base 43 m43 ((cursor c.state c.q n)) (0#64)
  obtain ⟨h43,l44⟩ := l43.store (j:=44) (word:=0#64) (ptr:=(cursor c.state c.q n)) (a:=(cursor c.state c.q n)) e
    (.Regidx 0) (.Regidx 14) 0 rfl ok (alignWrite e ok) (BitVec.add_zero _)
    (reg14 _ _ ((prepare_read (by decide)).trans ptr43))
    (show (rX_bits (.Regidx 0)).run (prepared c.base 43 m43) = .ok 0#64 _ from rfl) rfl
  have r43 : Recorded c (event c.base 43 (some ((cursor c.state c.q n),8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x14).map (fun y => (y + (0#64),8))) = _
    rw [ptr43]; simp
  have src44 : m44.regs.get? .x14 = some (cursor c.state c.q n) := by
    simp (disch := decide) only [m44,m43,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,x14,x15,BitVec.add_zero]
  have ex44 := Observed.RISCV64.execute_addi (prepared c.base 44 m44) _ (.Regidx 14) (.Regidx 14) 8 _
    (reg14 _ _ ((prepare_read (by decide)).trans src44)) (put14 _ _)
  let m45 := advanceRegister c.base 44 m44 .x14 (cursor c.state c.q n+8)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x14 (cursor c.state c.q n+8) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have bl : m45.regs.get? .x14 = some (cursor c.state c.q n+8) := by
    simp (disch := decide) only [m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,x14,x15,BitVec.add_zero]
  have br : m45.regs.get? .x15 = some (c.row + word (stride c.q)) := by
    simp (disch := decide) only [m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,x14,x15,BitVec.add_zero]
  let m46 := go c.base 45 43 m45 (cursor c.state c.q n+8 ≠ c.row + word (stride c.q))
  obtain ⟨h45,l46⟩ := l45.choose (j:=43) (k:=46) e rfl (cursor c.state c.q n+8 ≠ c.row + word (stride c.q)) (branch45 e l45 bl br)
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl

  have branch : (if cursor c.state c.q n+8 ≠ c.row + word (stride c.q) then (43 : Fin 58) else 46) =
      (if n+1 < c.q.tx then 43 else 46) := by
    simp only [Call.row,advanceCursor,e.valid.cursorNe c.state hn]
  rw [branch] at l46
  have m : m44.mem = (cleared c p s (n+1)).mem :=
    storeEq mem (cursor c.state c.q n) 0 p
  have d : Post c p s m44 := (Post.write e post (80+8*n) (by omega) (by unfold stride;omega) 0).same rfl
  have same : m46.mem = m44.mem := go_mem _ _ _ _ _
  refine ⟨m46,r43 (r44 (r45 (.done _))),l46,same.trans m,d.same same,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,x14,x15,advanceCursor,BitVec.add_zero]

theorem reset (e : Boundary c p s) (l : Live c p s t 43)
    (mem : t.mem = (filled c p s).mem) (post : Post c p s t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x13 : t.regs.get? .x13 = some (word c.q.head))
    (x14 : t.regs.get? .x14 = some (cursor c.state c.q 0))
    (x15 : t.regs.get? .x15 = some (c.row + word (stride c.q))) :
    ∃ u, SegmentAt c t (resetPath c c.q.tx) u ∧ Live c p s u 46 ∧
      u.mem = (cleared c p s c.q.tx).mem ∧ Post c p s u ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x13 = some (word c.q.head) := by
  have iter (n : Nat) (hn : n ≤ c.q.tx) :
      ∃ u, SegmentAt c t (resetPath c n) u ∧ Live c p s u (if n < c.q.tx then 43 else 46) ∧
        u.mem = (cleared c p s n).mem ∧ Post c p s u ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x13 = some (word c.q.head) ∧
      u.regs.get? .x14 = some (cursor c.state c.q n) ∧
      u.regs.get? .x15 = some (c.row + word (stride c.q)) := by
    induction n with
    | zero =>
      rw [if_pos (show 0 < c.q.tx from e.valid.words.1)]
      exact ⟨t,.done _,l,mem,post,x2,x10,x13,x14,x15⟩
    | succ n ih =>
      obtain ⟨v,pre,lv,m,h,a,b,d,g,w⟩ := ih (by omega)
      rw [if_pos (show n < c.q.tx from hn)] at lv
      obtain ⟨u,step,rest⟩ := clearOne e n hn lv m h a b d g w
      refine ⟨u,?_,rest⟩
      simpa only [resetPath,List.range_succ,List.flatMap_append,List.flatMap_singleton] using Segment.append pre step
  obtain ⟨u,seg,live,m,h,a,b,d,_⟩ := iter c.q.tx (Nat.le_refl _)
  rw [if_neg (Nat.lt_irrefl _)] at live
  exact ⟨u,seg,live,m,h,a,b,d⟩

end Libp2p.McPut.RISCV64
