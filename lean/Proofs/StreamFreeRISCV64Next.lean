import Proofs.StreamFreeRISCV64Branch
noncomputable section
namespace Libp2p.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem nextRun (e : Boundary c p s) (l : Live c p s t 31) (mem : t.mem = (retired c p s).mem)
    (d : Delta p c.edits (spills c p s) t)
    (more : word (right c.q) ≠ 0)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x12 : t.regs.get? .x12 = some (word (right c.q))) :
    ∃ u, SegmentAt c t (nextPath c) u ∧ Live c p s u 34 ∧
      u.mem = (unlinked c p s).mem ∧ Delta p c.edits (spills c p s) u ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) := by
  let m31 := t
  have l31 := l
  have lhs31 : m31.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,BitVec.add_zero]
  have rhs31 : m31.regs.get? .x12 = some (word (right c.q)) := by
    simp (disch := decide) only [m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,BitVec.add_zero]
  have ex31 := Observed.RISCV64.execute_add (prepared c.base 31 m31) _ (.Regidx 12) (.Regidx 10) (.Regidx 12) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs31)) (reg12 _ _ ((prepare_read (by decide)).trans rhs31)) (put12 _ _)
  let m32 := advanceRegister c.base 31 m31 .x12 (c.state + word (right c.q))
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x12 (c.state + word (right c.q)) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have ptr32 : m32.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,BitVec.add_zero]
  have ok32 : c.readable (c.request+104) 8 := ⟨rfl,.inr ⟨104,by decide,by decide,rfl⟩⟩
  have read32 : loadWord p m32 (c.request+104) = c.q.prev := by
    have h := requestAt e ((ownedChange e d).same (u:=m32) rfl) 104 (by decide)
    exact h.trans e.inputs.before
  let m33 := advanceRegister c.base 32 m32 .x13 (c.q.prev)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=(c.request)) (a:=c.request+104) (word:=c.q.prev) e
    (.Regidx 11) (.Regidx 13) 104 .x13 id rfl ok32 (alignRead e ok32) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr32))
    read32 put13 rfl (by decide) rfl
  have r32 : Recorded c (event c.base 32 (some (c.request+104,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x11).map (fun y => (y + (104#64),8))) = _
    rw [ptr32]; rfl
  obtain ⟨ok33,fit33⟩ := atState (a:=(c.state+word (right c.q))) e ((right c.q))
    (by have := e.valid.rightFit; omega) (by have := e.valid.alignment; unfold right; split <;> omega)
    (rfl)
  have ptr33 : m33.regs.get? .x12 = some (c.state+word (right c.q)) := by
    simp (disch := decide) only [m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,BitVec.add_zero]
  have val33 : m33.regs.get? .x13 = some (c.q.prev) := by
    simp (disch := decide) only [m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,BitVec.add_zero]
  let m34 := storeAdvanced p c.base 33 m33 ((c.state+word (right c.q))) (c.q.prev)
  obtain ⟨h33,l34⟩ := l33.store (j:=34) (word:=c.q.prev) (ptr:=(c.state+word (right c.q))) (a:=(c.state+word (right c.q))) e
    (.Regidx 13) (.Regidx 12) 0 rfl ok33 (alignWrite e ok33) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr33))
    (reg13 _ _ ((prepare_read (by decide)).trans val33)) rfl
  have r33 : Recorded c (event c.base 33 (some ((c.state+word (right c.q)),8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr33]; simp
  have d33 : Delta p c.edits (spills c p s) m34 :=
    (changed e (d.same (u:=m33) rfl) ok33 (c.q.prev) fit33).same rfl
  refine ⟨m34,r31 (r32 (r33 (.done _))),l34,?_,?_,?_,?_,?_⟩
  · rw [unlinked,unlink,if_neg more]
    exact storeEq (mem) ((c.state+word (right c.q))) (c.q.prev) p
  · exact d33.same rfl
  all_goals simp (disch := decide) only [m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,x10,x11,x12,BitVec.add_zero]

end Libp2p.StreamFree.RISCV64
