import Proofs.SeenAddRISCV64Reload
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


def testPath (c : Call) : List Observation := [event c.base 51 (some (c.state+1376,8)),
  event c.base 52,
  event c.base 53]

theorem testRun (e : Boundary c p s) (l : Live c p s t 51)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x13 : t.regs.get? .x13 = some (word c.q.head)) :
    ∃ u, SegmentAt c t (testPath c) u ∧ Live c p s u (if wraps c.q then 54 else 55) ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧
      u.regs.get? .x13 = some (word c.q.head+1) := by
  let m51 := t
  have l51 := l
  have ptr51 : m51.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have ok51 : c.readable (c.state+1376) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read51 : loadWord p m51 (c.state+1376) = word c.q.capacity := by
    exact post.cap
  let m52 := advanceRegister c.base 51 m51 .x14 (word c.q.capacity)
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=(c.state)) (a:=c.state+1376) (word:=word c.q.capacity) e
    (.Regidx 10) (.Regidx 14) 1376 .x14 id rfl ok51 (alignRead e ok51) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr51))
    read51 put14 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.state+1376,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x10).map (fun y => (y + (1376#64),8))) = _
    rw [ptr51]; rfl
  have src52 : m52.regs.get? .x13 = some (word c.q.head) := by
    simp (disch := decide) only [m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have ex52 := Observed.RISCV64.execute_addi (prepared c.base 52 m52) _ (.Regidx 13) (.Regidx 13) 1 _
    (reg13 _ _ ((prepare_read (by decide)).trans src52)) (put13 _ _)
  let m53 := advanceRegister c.base 52 m52 .x13 (word c.q.head+1)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x13 (word c.q.head+1) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have bl : m53.regs.get? .x13 = some (word c.q.head+1) := by
    simp (disch := decide) only [m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have br : m53.regs.get? .x14 = some (word c.q.capacity) := by
    simp (disch := decide) only [m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  let m54 := go c.base 53 55 m53 ((word c.q.head+1).toNat < (word c.q.capacity).toNat)
  obtain ⟨h53,l54⟩ := l53.choose (j:=55) (k:=54) e rfl ((word c.q.head+1).toNat < (word c.q.capacity).toNat) (branch53 e l53 bl br)
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl

  have cond : (if (word c.q.head+1).toNat < (word c.q.capacity).toNat then (55 : Fin 63) else 54) =
      (if wraps c.q then 54 else 55) := by
    by_cases f : wraps c.q
    · rw [if_pos f,if_neg (Nat.not_lt.mpr (e.valid.wrapTest.mpr f))]
    · rw [if_neg f,if_pos (Nat.lt_of_not_ge (mt e.valid.wrapTest.mp f))]
  rw [cond] at l54
  refine ⟨m54,r51 (r52 (r53 (.done _))),l54,go_mem _ _ _ _ _,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]

theorem normalize (e : Boundary c p s) (l : Live c p s t (if wraps c.q then 54 else 55))
    (x2 : t.regs.get? .x2 = some c.frame) (x10 : t.regs.get? .x10 = some c.state)
    (x13 : t.regs.get? .x13 = some (word c.q.head+1)) :
    ∃ u, SegmentAt c t (if wraps c.q then wrapPath c else []) u ∧ Live c p s u 55 ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧
      u.regs.get? .x13 = some (word (nextHead c.q)) := by
  by_cases f : wraps c.q
  · rw [if_pos f] at l
    rw [if_pos f,nextHead,if_pos f]
    let m54 := t
    have l54 := l
    have ex54 := Observed.RISCV64.execute_addi (prepared c.base 54 m54) _ (.Regidx 0) (.Regidx 13) 0 _
      (show (rX_bits (.Regidx 0)).run (prepared c.base 54 m54) = .ok 0#64 _ from rfl) (put13 _ _)
    let m55 := advanceRegister c.base 54 m54 .x13 (0#64)
    obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x13 (0#64) rfl (by decide) rfl ex54
    have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
    refine ⟨m55,r54 (.done _),l55,rfl,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,word,BitVec.add_zero]
  · rw [if_neg f] at l
    rw [if_neg f,nextHead,if_neg f]
    refine ⟨t,.done _,l,rfl,x2,x10,?_⟩
    rw [x13,word,BitVec.ofNat_add]; rfl

end Libp2p.SeenAdd.RISCV64
