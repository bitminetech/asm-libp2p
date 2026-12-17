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
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem testRun (e : Boundary c p s) (l : Live c p s t 46)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x13 : t.regs.get? .x13 = some (word c.q.head)) :
    ∃ u, SegmentAt c t (testPath c) u ∧ Live c p s u (if wraps c.q then 49 else 50) ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧
      u.regs.get? .x13 = some (word c.q.head+1) := by
  let m46 := t
  have l46 := l
  have ptr46 : m46.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m46,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have ok46 : c.readable (c.state+1400) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read46 : loadWord p m46 (c.state+1400) = word c.q.capacity := by
    exact post.cap
  let m47 := advanceRegister c.base 46 m46 .x14 (word c.q.capacity)
  obtain ⟨h46,l47⟩ := l46.load (j:=47) (ptr:=(c.state)) (a:=c.state+1400) (word:=word c.q.capacity) e
    (.Regidx 10) (.Regidx 14) 1400 .x14 id rfl ok46 (alignRead e ok46) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr46))
    read46 put14 rfl (by decide) rfl
  have r46 : Recorded c (event c.base 46 (some (c.state+1400,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x10).map (fun y => (y + (1400#64),8))) = _
    rw [ptr46]; rfl
  have src47 : m47.regs.get? .x13 = some (word c.q.head) := by
    simp (disch := decide) only [m47,m46,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have ex47 := Observed.RISCV64.execute_addi (prepared c.base 47 m47) _ (.Regidx 13) (.Regidx 13) 1 _
    (reg13 _ _ ((prepare_read (by decide)).trans src47)) (put13 _ _)
  let m48 := advanceRegister c.base 47 m47 .x13 (word c.q.head+1)
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x13 (word c.q.head+1) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  have bl : m48.regs.get? .x13 = some (word c.q.head+1) := by
    simp (disch := decide) only [m48,m47,m46,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have br : m48.regs.get? .x14 = some (word c.q.capacity) := by
    simp (disch := decide) only [m48,m47,m46,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  let m49 := go c.base 48 50 m48 ((word c.q.head+1).toNat < (word c.q.capacity).toNat)
  obtain ⟨h48,l49⟩ := l48.choose (j:=50) (k:=49) e rfl ((word c.q.head+1).toNat < (word c.q.capacity).toNat) (branch48 e l48 bl br)
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl

  have cond : (if (word c.q.head+1).toNat < (word c.q.capacity).toNat then (50 : Fin 58) else 49) =
      (if wraps c.q then 49 else 50) := by
    by_cases f : wraps c.q
    · rw [if_pos f,if_neg (Nat.not_lt.mpr (e.valid.wrapTest.mpr f))]
    · rw [if_neg f,if_pos (Nat.lt_of_not_ge (mt e.valid.wrapTest.mp f))]
  rw [cond] at l49
  refine ⟨m49,r46 (r47 (r48 (.done _))),l49,go_mem _ _ _ _ _,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m49,m48,m47,m46,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]

theorem normalize (e : Boundary c p s) (l : Live c p s t (if wraps c.q then 49 else 50))
    (x2 : t.regs.get? .x2 = some c.frame) (x10 : t.regs.get? .x10 = some c.state)
    (x13 : t.regs.get? .x13 = some (word c.q.head+1)) :
    ∃ u, SegmentAt c t (if wraps c.q then wrapPath c else []) u ∧ Live c p s u 50 ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧
      u.regs.get? .x13 = some (word (nextHead c.q)) := by
  by_cases f : wraps c.q
  · rw [if_pos f] at l
    rw [if_pos f,nextHead,if_pos f]
    let m49 := t
    have l49 := l
    have ex49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _ (.Regidx 0) (.Regidx 13) 0 _
      (show (rX_bits (.Regidx 0)).run (prepared c.base 49 m49) = .ok 0#64 _ from rfl) (put13 _ _)
    let m50 := advanceRegister c.base 49 m49 .x13 (0#64)
    obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x13 (0#64) rfl (by decide) rfl ex49
    have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
    refine ⟨m50,r49 (.done _),l50,rfl,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m50,m49,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,word,BitVec.add_zero]
  · rw [if_neg f] at l
    rw [if_neg f,nextHead,if_neg f]
    refine ⟨t,.done _,l,rfl,x2,x10,?_⟩
    rw [x13,word,BitVec.ofNat_add]; rfl

end Libp2p.McPut.RISCV64
