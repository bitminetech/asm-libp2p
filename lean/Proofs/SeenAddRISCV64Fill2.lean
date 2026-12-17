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


def zeroWordsPath (c : Call) : List Observation := [event c.base 47 (some (c.row+56,8)),
  event c.base 48 (some (c.row+72,8)),
  event c.base 49 (some (c.row+80,8)),
  event c.base 50 (some (c.row+88,8))]

theorem zeroWords (e : Boundary c p s) (l : Live c p s t 47) (mem : t.mem = (second c p s).mem)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x13 : t.regs.get? .x13 = some (word c.q.head))
    (x14 : t.regs.get? .x14 = some (c.row)) :
    ∃ u, SegmentAt c t (zeroWordsPath c) u ∧ Live c p s u 51 ∧ u.mem = (filled c p s).mem ∧
      Post c p s u ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (word c.q.head) ∧
      u.regs.get? .x14 = some (c.row) := by
  let m47 := t
  have l47 := l
  have ptr47 : m47.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m48 := storeAdvanced p c.base 47 m47 (c.row+56) (0#64)
  obtain ⟨h47,l48⟩ := l47.store (j:=48) (word:=0#64) (ptr:=c.row) (a:=c.row+56) e
    (.Regidx 0) (.Regidx 14) 56 rfl (rowWord c 56 (by decide) (by decide)) (alignWrite e (rowWord c 56 (by decide) (by decide))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr47))
    (show (rX_bits (.Regidx 0)).run (prepared c.base 47 m47) = .ok 0#64 _ from rfl) rfl
  have r47 : Recorded c (event c.base 47 (some (c.row+56,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x14).map (fun y => (y + (56#64),8))) = _
    rw [ptr47]; rfl
  have post48 : Post c p s m48 := (Post.write e post 56 (by decide) (by decide) (0#64)).same rfl
  have mem48 : m48.mem = (storeWord p (second c p s) (c.row+56) (0#64)).mem := storeEq mem (c.row+56) (0#64) p
  have ptr48 : m48.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m49 := storeAdvanced p c.base 48 m48 (c.row+72) (0#64)
  obtain ⟨h48,l49⟩ := l48.store (j:=49) (word:=0#64) (ptr:=c.row) (a:=c.row+72) e
    (.Regidx 0) (.Regidx 14) 72 rfl (rowWord c 72 (by decide) (by decide)) (alignWrite e (rowWord c 72 (by decide) (by decide))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr48))
    (show (rX_bits (.Regidx 0)).run (prepared c.base 48 m48) = .ok 0#64 _ from rfl) rfl
  have r48 : Recorded c (event c.base 48 (some (c.row+72,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x14).map (fun y => (y + (72#64),8))) = _
    rw [ptr48]; rfl
  have post49 : Post c p s m49 := (Post.write e post48 72 (by decide) (by decide) (0#64)).same rfl
  have mem49 : m49.mem = (storeWord p (storeWord p (second c p s) (c.row+56) (0#64)) (c.row+72) (0#64)).mem := storeEq mem48 (c.row+72) (0#64) p
  have ptr49 : m49.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m50 := storeAdvanced p c.base 49 m49 (c.row+80) (0#64)
  obtain ⟨h49,l50⟩ := l49.store (j:=50) (word:=0#64) (ptr:=c.row) (a:=c.row+80) e
    (.Regidx 0) (.Regidx 14) 80 rfl (rowWord c 80 (by decide) (by decide)) (alignWrite e (rowWord c 80 (by decide) (by decide))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr49))
    (show (rX_bits (.Regidx 0)).run (prepared c.base 49 m49) = .ok 0#64 _ from rfl) rfl
  have r49 : Recorded c (event c.base 49 (some (c.row+80,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x14).map (fun y => (y + (80#64),8))) = _
    rw [ptr49]; rfl
  have post50 : Post c p s m50 := (Post.write e post49 80 (by decide) (by decide) (0#64)).same rfl
  have mem50 : m50.mem = (storeWord p (storeWord p (storeWord p (second c p s) (c.row+56) (0#64)) (c.row+72) (0#64)) (c.row+80) (0#64)).mem := storeEq mem49 (c.row+80) (0#64) p
  have ptr50 : m50.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m51 := storeAdvanced p c.base 50 m50 (c.row+88) (0#64)
  obtain ⟨h50,l51⟩ := l50.store (j:=51) (word:=0#64) (ptr:=c.row) (a:=c.row+88) e
    (.Regidx 0) (.Regidx 14) 88 rfl (rowWord c 88 (by decide) (by decide)) (alignWrite e (rowWord c 88 (by decide) (by decide))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr50))
    (show (rX_bits (.Regidx 0)).run (prepared c.base 50 m50) = .ok 0#64 _ from rfl) rfl
  have r50 : Recorded c (event c.base 50 (some (c.row+88,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x14).map (fun y => (y + (88#64),8))) = _
    rw [ptr50]; rfl
  have post51 : Post c p s m51 := (Post.write e post50 88 (by decide) (by decide) (0#64)).same rfl
  have mem51 : m51.mem = (storeWord p (storeWord p (storeWord p (storeWord p (second c p s) (c.row+56) (0#64)) (c.row+72) (0#64)) (c.row+80) (0#64)) (c.row+88) (0#64)).mem := storeEq mem50 (c.row+88) (0#64) p
  refine ⟨m51,r47 (r48 (r49 (r50 (.done _)))),l51,mem51,post51,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]


end Libp2p.SeenAdd.RISCV64
