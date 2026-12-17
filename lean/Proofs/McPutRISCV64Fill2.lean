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


def stampWordsPath (c : Call) : List Observation := [event c.base 36 (some (c.request+136,8)),
  event c.base 37 (some (c.row+64,8)),
  event c.base 38,
  event c.base 39 (some (c.row+72,8))]

theorem stampWords (e : Boundary c p s) (l : Live c p s t 36) (mem : t.mem = (second c p s).mem)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x13 : t.regs.get? .x13 = some (word c.q.head))
    (x14 : t.regs.get? .x14 = some (c.row)) :
    ∃ u, SegmentAt c t (stampWordsPath c) u ∧ Live c p s u 40 ∧ u.mem = (filled c p s).mem ∧
      Post c p s u ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (word c.q.head) ∧
      u.regs.get? .x14 = some (c.row) := by
  let m36 := t
  have l36 := l
  have ptr36 : m36.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok36 : c.readable (c.request+136) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨136,by decide,by decide,rfl⟩)))⟩
  have read36 : loadWord p m36 (c.request+136) = c.q.window := by
    have h := requestAt e (ownedChange e post.delta) 136 (by decide)
    exact h.trans e.inputs.stamp
  let m37 := advanceRegister c.base 36 m36 .x15 (c.q.window)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=(c.request)) (a:=c.request+136) (word:=c.q.window) e
    (.Regidx 11) (.Regidx 15) 136 .x15 id rfl ok36 (alignRead e ok36) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr36))
    read36 put15 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.request+136,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x11).map (fun y => (y + (136#64),8))) = _
    rw [ptr36]; rfl
  have ptr37 : m37.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val37 : m37.regs.get? .x15 = some (c.q.window) := by
    simp (disch := decide) only [m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m38 := storeAdvanced p c.base 37 m37 (c.row+64) (c.q.window)
  obtain ⟨h37,l38⟩ := l37.store (j:=38) (word:=c.q.window) (ptr:=c.row) (a:=c.row+64) e
    (.Regidx 15) (.Regidx 14) 64 rfl (rowWord c 64 (by decide) (by unfold stride;omega)) (alignWrite e (rowWord c 64 (by decide) (by unfold stride;omega))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr37))
    (reg15 _ _ ((prepare_read (by decide)).trans val37)) rfl
  have r37 : Recorded c (event c.base 37 (some (c.row+64,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x14).map (fun y => (y + (64#64),8))) = _
    rw [ptr37]; rfl
  have post38 : Post c p s m38 := (Post.write e post 64 (by decide) (by unfold stride;omega) (c.q.window)).same rfl
  have mem38 : m38.mem = (storeWord p (second c p s) (c.row+64) (c.q.window)).mem := storeEq mem (c.row+64) (c.q.window) p
  have ex38 := Observed.RISCV64.execute_addi (prepared c.base 38 m38) _ (.Regidx 0) (.Regidx 15) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 38 m38) = .ok 0#64 _ from rfl) (put15 _ _)
  let m39 := advanceRegister c.base 38 m38 .x15 (1#64)
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x15 (1#64) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have ptr39 : m39.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val39 : m39.regs.get? .x15 = some (1#64) := by
    simp (disch := decide) only [m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m40 := storeAdvanced p c.base 39 m39 (c.row+72) (1#64)
  obtain ⟨h39,l40⟩ := l39.store (j:=40) (word:=1#64) (ptr:=c.row) (a:=c.row+72) e
    (.Regidx 15) (.Regidx 14) 72 rfl (rowWord c 72 (by decide) (by unfold stride;omega)) (alignWrite e (rowWord c 72 (by decide) (by unfold stride;omega))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr39))
    (reg15 _ _ ((prepare_read (by decide)).trans val39)) rfl
  have r39 : Recorded c (event c.base 39 (some (c.row+72,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x14).map (fun y => (y + (72#64),8))) = _
    rw [ptr39]; rfl
  have post40 : Post c p s m40 := (Post.write e post38 72 (by decide) (by unfold stride;omega) (1#64)).same rfl
  have mem40 : m40.mem = (storeWord p (storeWord p (second c p s) (c.row+64) (c.q.window)) (c.row+72) (1#64)).mem := storeEq mem38 (c.row+72) (1#64) p
  refine ⟨m40,r36 (r37 (r38 (r39 (.done _)))),l40,mem40,post40,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]


end Libp2p.McPut.RISCV64
