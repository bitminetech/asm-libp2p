import Proofs.OnDialRISCV64Fields
noncomputable section
namespace Libp2p.OnDial.RISCV64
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


def factorPath (c : Call) : List Observation := [event c.base 66 (some (c.state+1296,8)),
  event c.base 67,
  event c.base 68,
  event c.base 69,
  event c.base 70,
  event c.base 71]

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


theorem factor (e : Boundary c p s) (l : Live c p s t 66)
    (mem : t.mem = (configured c p s).mem) (tab : loadWord p (configured c p s) (c.state+1296) = word (OnDial.start c.q))
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (56#64))
    (x6 : t.regs.get? .x6 = some (header c.q))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x13 : t.regs.get? .x13 = some (offset c.q))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x11 : t.regs.get? .x11 = some (c.request)) :
    ∃ u, SegmentAt c t (factorPath c) u ∧ Live c p s u 72 ∧
      u.mem = (configured c p s).mem ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (56#64) ∧
      u.regs.get? .x6 = some (header c.q) ∧
      u.regs.get? .x7 = some (0x1b1fb1fb2#64) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x13 = some (offset c.q - word (OnDial.start c.q)) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x11 = some (c.request) := by
  let m66 := t
  have l66 := l
  have ptr66 : m66.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m66,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x11,BitVec.add_zero]
  have ok66 : c.readable (c.state+1296) 8 := ⟨rfl,.inr (.inr (.inr rfl))⟩
  have read66 : loadWord p m66 (c.state+1296) = word (OnDial.start c.q) := by
    exact (congrFun (sameRead p mem) _).trans tab
  let m67 := advanceRegister c.base 66 m66 .x7 (word (OnDial.start c.q))
  obtain ⟨h66,l67⟩ := l66.load (j:=67) (ptr:=(c.state)) (a:=c.state+1296) (word:=word (OnDial.start c.q)) e
    (.Regidx 10) (.Regidx 7) 1296 .x7 id rfl ok66 (alignRead e ok66) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr66))
    read66 put7 rfl (by decide) rfl
  have r66 : Recorded c (event c.base 66 (some (c.state+1296,8))) m66 m67 := by
    apply h66.recorded
    change event c.base 66 ((m66.regs.get? .x10).map (fun y => (y + (1296#64),8))) = _
    rw [ptr66]; rfl
  have lhs67 : m67.regs.get? .x13 = some (offset c.q) := by
    simp (disch := decide) only [m67,m66,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x11,BitVec.add_zero]
  have rhs67 : m67.regs.get? .x7 = some (word (OnDial.start c.q)) := by
    simp (disch := decide) only [m67,m66,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x11,BitVec.add_zero]
  have ex67 := Observed.RISCV64.execute_sub (prepared c.base 67 m67) _ (.Regidx 7) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs67)) (reg7 _ _ ((prepare_read (by decide)).trans rhs67)) (put13 _ _)
  let m68 := advanceRegister c.base 67 m67 .x13 ((offset c.q) - (word (OnDial.start c.q)))
  obtain ⟨h67,l68⟩ := l67.writeReg (j:=68) e .x13 ((offset c.q) - (word (OnDial.start c.q))) rfl (by decide) rfl ex67
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl

  have ex68 := ShellSize.RISCV64.execute_lui (prepared c.base 68 m68) (.Regidx 7) 217 _ (put7 _ _)
  let m69 := advanceRegister c.base 68 m68 .x7 (888832#64)
  obtain ⟨h68,l69⟩ := l68.writeReg (j:=69) e .x7 (888832#64) rfl (by decide) rfl ex68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have src69 : m69.regs.get? .x7 = some (888832#64) := by
    simp (disch := decide) only [m69,m68,m67,m66,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x11,BitVec.add_zero]
  have ex69 := Observed.RISCV64.execute_addi (prepared c.base 69 m69) _ (.Regidx 7) (.Regidx 7) 4057 _
    (reg7 _ _ ((prepare_read (by decide)).trans src69)) (put7 _ _)
  let m70 := advanceRegister c.base 69 m69 .x7 (888793#64)
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x7 (888793#64) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have src70 : m70.regs.get? .x7 = some (888793#64) := by
    simp (disch := decide) only [m70,m69,m68,m67,m66,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x11,BitVec.add_zero]
  have ex70 := execute_slli13 (prepared c.base 70 m70) _ (888793#64)
    (reg7 _ _ ((prepare_read (by decide)).trans src70)) (put7 _ _)
  let m71 := advanceRegister c.base 70 m70 .x7 (7280992256#64)
  obtain ⟨h70,l71⟩ := l70.writeReg (j:=71) e .x7 (7280992256#64) rfl (by decide) rfl ex70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  have src71 : m71.regs.get? .x7 = some (7280992256#64) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,m66,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x11,BitVec.add_zero]
  have ex71 := Observed.RISCV64.execute_addi (prepared c.base 71 m71) _ (.Regidx 7) (.Regidx 7) 4018 _
    (reg7 _ _ ((prepare_read (by decide)).trans src71)) (put7 _ _)
  let m72 := advanceRegister c.base 71 m71 .x7 (7280992178#64)
  obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x7 (7280992178#64) rfl (by decide) rfl ex71
  have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
  refine ⟨m72,r66 (r67 (r68 (r69 (r70 (r71 (.done _)))))),l72,mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m72,m71,m70,m69,m68,m67,m66,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x10,x12,x13,x14,x15,x11,BitVec.add_zero]

end Libp2p.OnDial.RISCV64
