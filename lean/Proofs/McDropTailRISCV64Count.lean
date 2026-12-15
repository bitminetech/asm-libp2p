import Proofs.McDropTailRISCV64Clear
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

def Retired (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 17 ∧ t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x11 = some c.key ∧ t.mem = (counted c p s).mem

theorem decrement (e : Boundary c p s) (nz : c.q.used ≠ 0) (h : Cleared c p s t) :
    ∃ u, Segment c.base c.caller t ((middleTrace c).drop 5 |>.take 3) u ∧ Retired c p s u := by
  obtain ⟨l14,sp,x,y,mem⟩ := h
  let m14 := t
  have rd := (((markFrame e).change mem).wordEq
    (e.metadataClear _ ⟨rfl,.inr (.inl rfl)⟩ e.countOutside)).trans e.data.1
  have p14 : m14.regs.get? .x10 = some (c.state) := x
  have ok14 : c.readable (count c.state) 8 := ⟨rfl,.inr (.inl rfl)⟩
  let m15 := advanceRegister c.base 14 m14 .x5 (word c.q.used)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.state) (a:=count c.state) (word:=word c.q.used) e
    (.Regidx 10) (.Regidx 5) 1552 .x5 id rfl ok14 (e.access _ (.inl ok14)).1 rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p14)) rd put5 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (count c.state,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x10).map (fun x => (x + (1552#64),8))) = _
    rw [p14]; rfl
  have old : m15.regs.get? .x5 = some (word c.q.used) := advance_known _ _ _ _ _ (by decide)
  have sub := Observed.RISCV64.execute_addi (prepared c.base 15 m15) _ (.Regidx 5) (.Regidx 5)
    (-1#12) (word c.q.used) (reg5 _ _ ((prepare_read (by decide)).trans old)) (put5 _ _)
  have diff : word c.q.used + sign_extend (m := 64) (-1#12) = word (c.q.used-1) := by
    rw [← (countFacts e.valid nz).2,BitVec.sub_eq_add_neg]; rfl
  rw [diff] at sub
  let m16 := advanceRegister c.base 15 m15 .x5 (word (c.q.used-1))
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x5 (word (c.q.used-1)) rfl (by decide) rfl sub
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have num : m16.regs.get? .x5 = some (word (c.q.used-1)) := advance_known _ _ _ _ _ (by decide)
  have mem17 : (storeWord p m16 (count c.state) (word (c.q.used-1))).mem = (counted c p s).mem :=
    storeEq (t:=m16) mem
  have p16 : m16.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m16,m15,m14,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,x]
  have ok16 : c.writable (count c.state) := .inr (.inr rfl)
  let m17 := storeAdvanced p c.base 16 m16 (count c.state) (word (c.q.used-1))
  obtain ⟨h16,st17⟩ := l16.store (ptr:=c.state) (a:=count c.state) (word:=word (c.q.used-1)) e
    (.Regidx 5) (.Regidx 10) 1552 rfl ok16 (e.access _ (.inr ok16)).1 rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p16)) (reg5 _ _ ((prepare_read (by decide)).trans num))
  have l17 : Live c p s m17 17 :=
    ⟨st17,((countFrame e).change mem17).loaded e (fun _ x => .inl x),(read_put _ _ _).trans (congrArg some (pc_next c.base 16 17 rfl))⟩
  have r16 : Recorded c (event c.base 16 (some (count c.state,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x10).map (fun x => (x + (1552#64),8))) = _
    rw [p16]; rfl
  refine ⟨m17,(r14 (r15 (r16 (.done _)))),l17,?_,?_,?_,mem17⟩
  all_goals simp (disch := decide) only [m17,m16,m15,m14,store_other,advance_other,x,y,sp]

end Libp2p.McDropTail.RISCV64
