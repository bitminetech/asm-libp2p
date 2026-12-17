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


def factorPath (c : Call) : List Observation := [event c.base 47 (some (c.state+1296,8)),
  event c.base 48,
  event c.base 49,
  event c.base 50,
  event c.base 51,
  event c.base 52]

theorem execute_slli13 (s after : Machine) (value : BitVec 64)
    (read : (rX_bits (.Regidx 7)).run s = .ok value s)
    (write : (wX_bits (.Regidx 7) (value <<< (13 : Nat))).run s = .ok () after) :
    (execute_SHIFTIOP 13 (.Regidx 7) (.Regidx 7) .SLLI).run s =
      .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (13 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) =
        value <<< (13 : Nat) := by rfl
  erw [bits, write]
  rfl


theorem factor (e : Boundary c p s) (l : Live c p s t 47)
    (mem : t.mem = (configured c p s).mem) (v : Current c p s) (nz : offset c.q ≠ 0)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (32#64))
    (x6 : t.regs.get? .x6 = some (header c.q))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x13 : t.regs.get? .x13 = some (offset c.q))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x17 : t.regs.get? .x17 = some (c.q.token)) :
    ∃ u, SegmentAt c t (factorPath c) u ∧ Live c p s u 53 ∧
      u.mem = (configured c p s).mem ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (32#64) ∧
      u.regs.get? .x6 = some (header c.q) ∧
      u.regs.get? .x7 = some (0x1b1fb1fb2#64) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x13 = some (offset c.q - word (OnAccepted.start c.q)) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x17 = some (c.q.token) := by
  let m47 := t
  have l47 := l
  have ptr47 : m47.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x17,BitVec.add_zero]
  have ok47 : c.readable (c.state+1296) 8 := ⟨rfl,.inr (.inr (.inr rfl))⟩
  have read47 : loadWord p m47 (c.state+1296) = word (OnAccepted.start c.q) := by
    exact (congrFun (sameRead p mem) _).trans (tableAfter e nz v)
  let m48 := advanceRegister c.base 47 m47 .x7 (word (OnAccepted.start c.q))
  obtain ⟨h47,l48⟩ := l47.load (j:=48) (ptr:=(c.state)) (a:=c.state+1296) (word:=word (OnAccepted.start c.q)) e
    (.Regidx 10) (.Regidx 7) 1296 .x7 id rfl ok47 (alignRead e ok47) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr47))
    read47 put7 rfl (by decide) rfl
  have r47 : Recorded c (event c.base 47 (some (c.state+1296,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x10).map (fun y => (y + (1296#64),8))) = _
    rw [ptr47]; rfl
  have lhs48 : m48.regs.get? .x13 = some (offset c.q) := by
    simp (disch := decide) only [m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x17,BitVec.add_zero]
  have rhs48 : m48.regs.get? .x7 = some (word (OnAccepted.start c.q)) := by
    simp (disch := decide) only [m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x17,BitVec.add_zero]
  have ex48 := Observed.RISCV64.execute_sub (prepared c.base 48 m48) _ (.Regidx 7) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs48)) (reg7 _ _ ((prepare_read (by decide)).trans rhs48)) (put13 _ _)
  let m49 := advanceRegister c.base 48 m48 .x13 ((offset c.q) - (word (OnAccepted.start c.q)))
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x13 ((offset c.q) - (word (OnAccepted.start c.q))) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl

  have ex49 := ShellSize.RISCV64.execute_lui (prepared c.base 49 m49) (.Regidx 7) 217 _ (put7 _ _)
  let m50 := advanceRegister c.base 49 m49 .x7 (888832#64)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x7 (888832#64) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have src50 : m50.regs.get? .x7 = some (888832#64) := by
    simp (disch := decide) only [m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x17,BitVec.add_zero]
  have ex50 := Observed.RISCV64.execute_addi (prepared c.base 50 m50) _ (.Regidx 7) (.Regidx 7) 4057 _
    (reg7 _ _ ((prepare_read (by decide)).trans src50)) (put7 _ _)
  let m51 := advanceRegister c.base 50 m50 .x7 (888793#64)
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x7 (888793#64) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have src51 : m51.regs.get? .x7 = some (888793#64) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x17,BitVec.add_zero]
  have ex51 := execute_slli13 (prepared c.base 51 m51) _ (888793#64)
    (reg7 _ _ ((prepare_read (by decide)).trans src51)) (put7 _ _)
  let m52 := advanceRegister c.base 51 m51 .x7 (7280992256#64)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x7 (7280992256#64) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have src52 : m52.regs.get? .x7 = some (7280992256#64) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x17,BitVec.add_zero]
  have ex52 := Observed.RISCV64.execute_addi (prepared c.base 52 m52) _ (.Regidx 7) (.Regidx 7) 4018 _
    (reg7 _ _ ((prepare_read (by decide)).trans src52)) (put7 _ _)
  let m53 := advanceRegister c.base 52 m52 .x7 (7280992178#64)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x7 (7280992178#64) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  refine ⟨m53,r47 (r48 (r49 (r50 (r51 (r52 (.done _)))))),l53,mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x17,BitVec.add_zero]

end Libp2p.OnAccepted.RISCV64
