import Proofs.McDropTailRISCV64Saved
noncomputable section
namespace Libp2p.McDropTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

def Cleared (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 14 ∧ t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x11 = some c.key ∧ t.mem = (marked c p s).mem

theorem clearRow (e : Boundary c p s) (nz : c.q.used ≠ 0) (h : AfterFree c p s t) :
    ∃ u, Segment c.base c.caller t (List.take 5 (middleTrace c)) u ∧ Cleared c p s u := by
  obtain ⟨l9,sp,mem⟩ := h
  obtain ⟨x,y,z⟩ := readValues e nz mem
  let m9 := t
  have p9 : m9.regs.get? .x2 = some (c.frame) := sp
  have ok9 : c.readable (c.frame) 8 := ⟨rfl,.inl (.inl rfl)⟩
  let m10 := advanceRegister c.base 9 m9 .x10 (c.state)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.frame) (a:=c.frame) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 0 .x10 id rfl ok9 (e.access _ (.inl ok9)).1 (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans p9)) x put10 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun x => (x + (0#64),8))) = _
    rw [p9]; simp only [Option.map_some,BitVec.add_zero]
  have p10 : m10.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m10,m9,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,sp]
  have ok10 : c.readable (c.frame+8) 8 := ⟨rfl,.inl (.inr (.inl rfl))⟩
  let m11 := advanceRegister c.base 10 m10 .x11 (c.key)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.frame) (a:=c.frame+8) (word:=c.key) e
    (.Regidx 2) (.Regidx 11) 8 .x11 id rfl ok10 (e.access _ (.inl ok10)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p10)) y put11 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+8,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p10]; rfl
  have p11 : m11.regs.get? .x11 = some (c.key) := by
    simp (disch := decide) only [m11,m10,advance_other,store_other,advance_known,jumped_read,redirected,proceeded]
  have ok11 : c.readable (c.key+32) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  let m12 := advanceRegister c.base 11 m11 .x5 (word (row c.q))
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.key) (a:=c.key+32) (word:=word (row c.q)) e
    (.Regidx 11) (.Regidx 5) 32 .x5 id rfl ok11 (e.access _ (.inl ok11)).1 rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p11)) z put5 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.key+32,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x11).map (fun x => (x + (32#64),8))) = _
    rw [p11]; rfl
  have arg : m12.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m12,m11,m10,advance_other,store_other,advance_known,jumped_read,redirected,proceeded]
  have ofs : m12.regs.get? .x5 = some (word (row c.q)) := advance_known _ _ _ _ _ (by decide)
  have add12 := Observed.RISCV64.execute_add (prepared c.base 12 m12) _
    (.Regidx 5) (.Regidx 10) (.Regidx 5) (c.state) (word (row c.q))
    (reg10 _ _ ((prepare_read (by decide)).trans arg))
    (reg5 _ _ ((prepare_read (by decide)).trans ofs)) (put5 _ _)
  let m13 := advanceRegister c.base 12 m12 .x5 (c.state+word (row c.q))
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x5 (c.state+word (row c.q)) rfl (by decide) rfl add12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have mem14 : (storeWord p m13 (flag c.state c.q) 0).mem = (marked c p s).mem :=
    storeEq (t:=m13) mem
  have p13 : m13.regs.get? .x5 = some (c.state+word (row c.q)) := advance_known _ _ _ _ _ (by decide)
  have ok13 : c.writable (flag c.state c.q) := .inr (.inl rfl)
  let m14 := storeAdvanced p c.base 13 m13 (flag c.state c.q) (0#64)
  obtain ⟨h13,st14⟩ := l13.store (ptr:=c.state+word (row c.q)) (a:=flag c.state c.q) (word:=0#64) e
    (.Regidx 0) (.Regidx 5) 72 rfl ok13 (e.access _ (.inr ok13)).1 rfl
    (reg5 _ _ ((prepare_read (by decide)).trans p13)) rfl
  have l14 : Live c p s m14 14 :=
    ⟨st14,((markFrame e).change mem14).loaded e (fun _ x => .inl (beforePrior c _ x)),(read_put _ _ _).trans (congrArg some (pc_next c.base 13 14 rfl))⟩
  have r13 : Recorded c (event c.base 13 (some (flag c.state c.q,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x5).map (fun x => (x + (72#64),8))) = _
    rw [p13]; rfl
  refine ⟨m14,(r9 (r10 (r11 (r12 (r13 (.done _)))))),l14,?_,?_,?_,mem14⟩
  all_goals simp (disch := decide) only [m14,m13,m12,m11,m10,m9,store_other,advance_other,advance_known,sp]

end Libp2p.McDropTail.RISCV64
