import Proofs.ScoreRejectedRISCV64Start
import Proofs.ScoreRejectedRISCV64Read
import Proofs.ScoreRejectedRISCV64Transfer
import Proofs.ScoreRejectedRISCV64Control
noncomputable section
namespace Libp2p.ScoreRejected.RISCV64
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



theorem part {a : Word} {k : Nat} (hk : k+8 ≤ 40) (eq : a = c.frame+24+word k) :
    ∀ i < 8, c.edits (address a i) := by
  intro i hi
  refine .inl ⟨⟨k + i,by omega⟩,?_⟩
  simp [address,eq,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem initialized (e : Boundary c p s) : Saved c p s (started c p s) := by
  have w : c.writable (c.frame+48) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  have z : c.writable (c.frame+56) := .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
  have d0 := Delta.refl p c.edits (spills c p s)
  have d1 := Delta.word e d0 w (part (k:=24) (by decide) (by rw [BitVec.add_assoc]; rfl)) (word c.q.cfg.topic)
  have d2 := Delta.word e d1 z (part (k:=32) (by decide) (by rw [BitVec.add_assoc]; rfl)) 1
  unfold started initRequest Call.input
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact d2

theorem spilledHeader (e : Boundary c p s) :
    Header (loadWord p (spills c p s)) c.request c.q := by
  have eq (k : Nat) (hk : k+8 ≤ 48) :
      loadWord p (spills c p s) (c.request+word k) = loadWord p s (c.request+word k) := by
    apply mapped_equal
    intro i hi
    apply (spillDelta e).view
    intro x hx
    apply e.requestApart x hx
    unfold word
    rw [address_offset]
    exact region_contains_offset _ e.requestValid _ (show k + i < 48 by omega)
  have a := eq 0 (by decide)
  simp [word] at a
  exact ⟨a.trans e.header.1,(eq 8 (by decide)).trans e.header.2⟩

theorem init (e : Boundary c p s) (h : Ready c p s t 3 (spills c p s))
    (req : t.regs.get? .x11 = some c.request) :
    ∃ u, Segment c.base c.caller t (initTrace c) u ∧ Ready c p s u 9 (started c p s) ∧
      u.regs.get? .x12 = some (first c.request) ∧ u.regs.get? .x14 = some (word c.q.rows.length) ∧
      controls u = controls t := by
  obtain ⟨l3,sp,mem⟩ := h
  let m := spills c p s
  let m3 := t
  have ptr3 : m3.regs.get? .x11 = some (c.request) := by
    exact req
  have ok3 : c.readable (c.request) 8 := .inl ⟨rfl,.inr (.inl rfl)⟩
  have read3 : loadWord p m3 (c.request) = word c.q.cfg.topic := by
    have same : m3.mem = m.mem := mem
    rw [sameRead p same]
    exact (spilledHeader e).1
  let m4 := advanceRegister c.base 3 m3 .x13 (word c.q.cfg.topic)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.request) (a:=c.request) (word:=word c.q.cfg.topic) e
    (.Regidx 11) (.Regidx 13) 0 .x13 id rfl ok3 (alignRead e ok3) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr3)) read3 put13 rfl (by decide) rfl
  have r3 : Recorded c (event c.base 3 (some (c.request,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr3]; simp
  have ptr4 : m4.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m4,m3,go_other,advance_other,advance_known,sp,req,store_other,controls]
  have ok4 : c.readable (c.request+8) 8 := .inl ⟨rfl,.inr (.inr rfl)⟩
  have read4 : loadWord p m4 (c.request+8) = word c.q.rows.length := by
    have same : m4.mem = m.mem := mem
    rw [sameRead p same]
    exact (spilledHeader e).2
  let m5 := advanceRegister c.base 4 m4 .x14 (word c.q.rows.length)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.request) (a:=c.request+8) (word:=word c.q.rows.length) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok4 (alignRead e ok4) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr4)) read4 put14 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.request+8,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [ptr4]; rfl
  have src5 : m5.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m5,m4,m3,go_other,advance_other,advance_known,sp,req,store_other,controls]
  let m6 := advanceRegister c.base 5 m5 .x12 (first c.request)
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 5 m5)
    (put (prepared c.base 5 m5) .x12 (first c.request)) (.Regidx 11) (.Regidx 12) (22) (c.request)
    (reg11 _ _ ((prepare_read (by decide)).trans src5)) rfl
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x12 (first c.request) rfl (by decide) rfl ex5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have sp6 : m6.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m6,m5,m4,m3,go_other,advance_other,advance_known,sp,req,store_other,controls]
  have val6 : m6.regs.get? .x13 = some (word c.q.cfg.topic) := by
    simp (disch := decide) only [m6,m5,m4,m3,go_other,advance_other,advance_known,sp,req,store_other,controls]
  have ok6 : c.writable (c.frame+48) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  let m7 := storeAdvanced p c.base 6 m6 (c.frame+48) (word c.q.cfg.topic)
  obtain ⟨h6,l7⟩ := l6.store (j:=7) (word:=word c.q.cfg.topic) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 13) (.Regidx 2) 48 rfl ok6 (alignWrite e ok6) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp6))
    (reg13 _ _ ((prepare_read (by decide)).trans val6)) rfl
  have r6 : Recorded c (event c.base 6 (some (c.frame+48,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [sp6]; rfl
  let m8 := advanceRegister c.base 7 m7 .x15 (1)
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 7 m7)
    (put (prepared c.base 7 m7) .x15 (1)) (.Regidx 0) (.Regidx 15) (1) (0)
    rfl rfl
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x15 (1) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have sp8 : m8.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,go_other,advance_other,advance_known,sp,req,store_other,controls]
  have val8 : m8.regs.get? .x15 = some (1) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,go_other,advance_other,advance_known,sp,req,store_other,controls]
  have ok8 : c.writable (c.frame+56) := .inr (.inr (.inr (.inr (.inr (.inr (rfl))))))
  let m9 := storeAdvanced p c.base 8 m8 (c.frame+56) (1)
  obtain ⟨h8,l9⟩ := l8.store (j:=9) (word:=1) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 15) (.Regidx 2) 56 rfl ok8 (alignWrite e ok8) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp8))
    (reg15 _ _ ((prepare_read (by decide)).trans val8)) rfl
  have r8 : Recorded c (event c.base 8 (some (c.frame+56,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [sp8]; rfl

  refine ⟨m9,r3 (r4 (r5 (r6 (r7 (r8 (.done _)))))),⟨l9,?_,?_⟩,?_,?_,?_⟩
  case refine_2 =>
    unfold started initRequest Call.input
    rw [BitVec.add_assoc,BitVec.add_assoc]
    exact storeEq (storeEq mem (c.frame+48) (word c.q.cfg.topic) p) (c.frame+56) 1 p
  all_goals simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,go_other,advance_other,advance_known,sp,req,store_other,controls]

end Libp2p.ScoreRejected.RISCV64
