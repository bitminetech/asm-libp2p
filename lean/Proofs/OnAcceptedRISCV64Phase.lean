import Proofs.SlotRISCV64Steps
import Proofs.OnAcceptedRISCV64Row
noncomputable section
namespace Libp2p.OnAccepted.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def phasePath (c : Call) : List Observation := [event c.base 40 (some (c.row,8)),
  event c.base 41,
  event c.base 42,
  event c.base 43,
  event c.base 44 (some (c.row,8)),
  event c.base 45,
  event c.base 46]


theorem setPhase (e : Boundary c p s) (l : Live c p s t 40)
    (mem : t.mem = (addressed c p s).mem) (v : Current c p s)
    (nz : offset c.q ≠ 0) (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (c.row))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x13 : t.regs.get? .x13 = some (offset c.q))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x16 : t.regs.get? .x16 = some (word (room c.q)))
    (x17 : t.regs.get? .x17 = some (c.q.token)) :
    ∃ u, SegmentAt c t (phasePath c) u ∧ Live c p s u (if room c.q < 32 then 66 else 47) ∧
      u.mem = (configured c p s).mem ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (32#64) ∧
      u.regs.get? .x6 = some (header c.q) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x13 = some (offset c.q) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x17 = some (c.q.token) := by
  let m40 := t
  have l40 := l
  have ptr40 : m40.regs.get? .x5 = some (c.row) := by
    simp (disch := decide) only [m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ok40 : c.readable (c.row) 8 := ⟨rfl,.inl (headerW e nz)⟩
  have read40 : loadWord p m40 (c.row) = header c.q := by
    exact (congrFun (sameRead p mem) _).trans (priorHeader e nz v)
  let m41 := advanceRegister c.base 40 m40 .x6 (header c.q)
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=(c.row)) (a:=c.row) (word:=header c.q) e
    (.Regidx 5) (.Regidx 6) 0 .x6 id rfl ok40 (alignRead e ok40) (BitVec.add_zero _)
    (reg5 _ _ ((prepare_read (by decide)).trans ptr40))
    read40 put6 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (c.row,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x5).map (fun y => (y + (0#64),8))) = _
    rw [ptr40]; simp
  have ex41 := Observed.RISCV64.execute_addi (prepared c.base 41 m41) _ (.Regidx 0) (.Regidx 7) 2 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 41 m41) = .ok 0#64 _ from rfl) (put7 _ _)
  let m42 := advanceRegister c.base 41 m41 .x7 (2#64)
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x7 (2#64) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have src42 : m42.regs.get? .x7 = some (2#64) := by
    simp (disch := decide) only [m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ex42 := Slot.RISCV64.execute_slli (prepared c.base 42 m42) _ (.Regidx 7) (.Regidx 7) (2#64)
    (reg7 _ _ ((prepare_read (by decide)).trans src42)) (put7 _ _)
  let m43 := advanceRegister c.base 42 m42 .x7 ((2#64) <<< 32)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x7 ((2#64) <<< 32) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  have lhs43 : m43.regs.get? .x6 = some (header c.q) := by
    simp (disch := decide) only [m43,m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have rhs43 : m43.regs.get? .x7 = some (8589934592#64) := by
    simp (disch := decide) only [m43,m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
    rfl
  have ex43 := Observed.RISCV64.execute_add (prepared c.base 43 m43) _ (.Regidx 7) (.Regidx 6) (.Regidx 7) _ _
    (reg6 _ _ ((prepare_read (by decide)).trans lhs43)) (reg7 _ _ ((prepare_read (by decide)).trans rhs43)) (put7 _ _)
  rw [show header c.q + 8589934592#64 = security c.q from enterSecurity c.q] at ex43
  let m44 := advanceRegister c.base 43 m43 .x7 (security c.q)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x7 (security c.q) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have ptr44 : m44.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have val44 : m44.regs.get? .x7 = some (security c.q) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  let m45 := storeAdvanced p c.base 44 m44 (c.row) (security c.q)
  obtain ⟨h44,l45⟩ := l44.store (j:=45) (word:=security c.q) (ptr:=c.row) (a:=c.row) e
    (.Regidx 7) (.Regidx 5) 0 rfl (headerW e nz) (alignWrite e (headerW e nz)) (BitVec.add_zero _)
    (reg5 _ _ ((prepare_read (by decide)).trans ptr44))
    (reg7 _ _ ((prepare_read (by decide)).trans val44)) rfl
  have r44 : Recorded c (event c.base 44 (some (c.row,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x5).map (fun y => (y + (0#64),8))) = _
    rw [ptr44]; simp
  have ex45 := Observed.RISCV64.execute_addi (prepared c.base 45 m45) _ (.Regidx 0) (.Regidx 5) 32 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 45 m45) = .ok 0#64 _ from rfl) (put5 _ _)
  let m46 := advanceRegister c.base 45 m45 .x5 (32#64)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x5 (32#64) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have bl : m46.regs.get? .x16 = some (word (room c.q)) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have br : m46.regs.get? .x5 = some (32#64) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have cond := branch46 e l46 bl br
  dsimp only at cond
  rw [roomNat e.valid,show (32#64).toNat = 32 from rfl] at cond
  let m47 := go c.base 46 66 m46 (room c.q < 32)
  obtain ⟨h46,l47⟩ := l46.choose (j:=66) (k:=47) e rfl (room c.q < 32) cond
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  refine ⟨m47,r40 (r41 (r42 (r43 (r44 (r45 (r46 (.done _))))))),l47,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Eq.trans (go_mem _ _ _ _ _) (storeEq mem c.row (security c.q) p)
  all_goals simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x12,x13,x14,x15,x16,x17,BitVec.add_zero]

end Libp2p.OnAccepted.RISCV64
