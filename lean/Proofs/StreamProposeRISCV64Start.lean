import Proofs.StreamProposeRISCV64Control
noncomputable section
namespace Libp2p.StreamPropose.RISCV64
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

open StreamQueue (Bytes Clear)

def Initial (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t (if c.q.proposals = 0 then 8 else 19) ∧
  t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x6 = some c.stream ∧ t.regs.get? .x7 = some (word c.q.proposals) ∧
  t.mem = (pair c p s).mem

theorem first (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (firstTrace c) t ∧ Initial c p s t := by
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-64)
    ((prepare_read (by decide)).trans e.stack)
  have adjust : c.stack + (-64 : BitVec 12).signExtend 64 = c.frame := by rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 (c.frame)
  obtain ⟨h0,l1⟩ := l0.writeReg (j:=1) e .x2 (c.frame) rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := h0.recorded rfl
  have link : m1.regs.get? .x1 = some c.caller :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.returnPtr
  have p1 : m1.regs.get? .x2 = some (c.frame) := advance_known _ _ _ _ _ (by decide)
  have ok1 : c.writable (c.frame+8) := .inl rfl
  let m2 := storeAdvanced p c.base 1 m1 (c.frame+8) (c.caller)
  obtain ⟨h1,st2⟩ := l1.store (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 1) (.Regidx 2) 8 rfl ok1 (e.access _ (.inr ok1)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p1)) (read_x1 _ _ ((prepare_read (by decide)).trans link))
  have l2 : Live c p s m2 2 :=
    ⟨st2,(savedFrame e).loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 1 2 rfl))⟩
  have r1 : Recorded c (event c.base 1 (some (c.frame+8,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p1]; rfl

  have f2 : Frame p c.localBytes s m2 := (savedFrame e).change rfl
  have rd := (f2.wordEq e.keyApart).trans e.data.1
  have p2 : m2.regs.get? .x11 = some (c.key) := by
    simp (disch := decide) only [m2,m1,advance_other,store_other,advance_known,e.inputPtr]
  have ok2 : c.readable (c.key) 8 := ⟨rfl,(.inr (.inl rfl))⟩
  let m3 := advanceRegister c.base 2 m2 .x5 (word c.q.stream)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.key) (a:=c.key) (word:=word c.q.stream) e
    (.Regidx 11) (.Regidx 5) 0 .x5 id rfl ok2 (e.access _ (.inl ok2)).1 (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans p2)) rd put5 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (c.key,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x11).map (fun x => (x + (0#64),8))) = _
    rw [p2]; simp only [Option.map_some,BitVec.add_zero]
  have v3 : m3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,store_other,advance_known,e.statePtr]
  have p3 : m3.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m3,m2,m1,advance_other,store_other,advance_known]
  have ok3 : c.writable (c.frame+16) := (.inr (.inl rfl))
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+16) (c.state)
  obtain ⟨h3,st4⟩ := l3.store (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 10) (.Regidx 2) 16 rfl ok3 (e.access _ (.inr ok3)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p3)) (reg10 _ _ ((prepare_read (by decide)).trans v3))
  have f4 : Frame p c.localBytes s m4 :=
    f2.trans (stackFrame (v:=c.state) e ok3 m3)
  have l4 : Live c p s m4 4 :=
    ⟨st4,f4.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 3 4 rfl))⟩
  have r3 : Recorded c (event c.base 3 (some (c.frame+16,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun x => (x + 16#64,8))) = _
    rw [p3]; rfl
  have v4 : m4.regs.get? .x5 = some (word c.q.stream) := by
    simp (disch := decide) only [m4,m3,advance_other,store_other,advance_known]
  have p4 : m4.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m4,advance_other,store_other,advance_known,p3]
  have ok4 : c.writable (c.frame+24) := (.inr (.inr (.inl rfl)))
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+24) (word c.q.stream)
  obtain ⟨h4,st5⟩ := l4.store (ptr:=c.frame) (a:=c.frame+24) (word:=word c.q.stream) e
    (.Regidx 5) (.Regidx 2) 24 rfl ok4 (e.access _ (.inr ok4)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p4)) (reg5 _ _ ((prepare_read (by decide)).trans v4))
  have f5 : Frame p c.localBytes s m5 :=
    f4.trans (stackFrame (v:=word c.q.stream) e ok4 m4)
  have l5 : Live c p s m5 5 :=
    ⟨st5,f5.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 4 5 rfl))⟩
  have r4 : Recorded c (event c.base 4 (some (c.frame+24,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map (fun x => (x + 24#64,8))) = _
    rw [p4]; rfl
  have a5 : m5.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m5,m4,advance_other,store_other,advance_known,v3]
  have v5 : m5.regs.get? .x5 = some (word c.q.stream) := by
    simp (disch := decide) only [m5,advance_other,store_other,advance_known,v4]
  have add5 := Observed.RISCV64.execute_add (prepared c.base 5 m5) _
    (.Regidx 5) (.Regidx 10) (.Regidx 6) (c.state) (word c.q.stream)
    (reg10 _ _ ((prepare_read (by decide)).trans a5))
    (reg5 _ _ ((prepare_read (by decide)).trans v5)) (put6 _ _)
  let m6 := advanceRegister c.base 5 m5 .x6 (c.stream)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x6 (c.stream) rfl (by decide) rfl add5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have p6 : m6.regs.get? .x6 = some (c.stream) := advance_known _ _ _ _ _ (by decide)
  have ok6 : c.readable (c.stream+288) 8 := ⟨rfl,(.inr (.inr (.inl rfl)))⟩
  let m7 := advanceRegister c.base 6 m6 .x7 (word c.q.proposals)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.stream) (a:=c.stream+288) (word:=word c.q.proposals) e
    (.Regidx 6) (.Regidx 7) 288 .x7 id rfl ok6 (e.access _ (.inl ok6)).1 rfl
    (reg6 _ _ ((prepare_read (by decide)).trans p6)) ((f5.wordEq e.listApart).trans e.data.2.1) put7 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.stream+288,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x6).map (fun x => (x + (288#64),8))) = _
    rw [p6]; rfl
  have v7 : m7.regs.get? .x7 = some (word c.q.proposals) := advance_known _ _ _ _ _ (by decide)
  have ex7 := branch7 e l7 v7
  by_cases side : c.q.proposals = 0
  · have eq : word c.q.proposals = 0#64 := by rw [side]
    simp only [if_neg (fun h => h eq : ¬ word c.q.proposals ≠ 0#64)] at ex7
    obtain ⟨h7,l8⟩ := l7.fall (j:=8) e rfl ex7
    let final := proceed c.base 7 m7
    have r7 : Recorded c (event c.base 7) m7 final := h7.recorded rfl
    refine ⟨final, r0 ( r1 ( r2 ( r3 ( r4 ( r5 ( r6 ( r7 ( .done _)))))))),by rwa [if_pos side],?_,?_,?_,?_,rfl⟩
    all_goals simp (disch := decide) only [final,proceeded,m7,m6,a5,m5,advance_known,advance_other,store_other,p4,a5,v3,m4]
  · have eq : word c.q.proposals ≠ 0#64 := by
      intro z
      have bad := congrArg BitVec.toNat z
      simp [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt e.valid.list] at bad
      contradiction
    simp only [if_pos eq] at ex7
    obtain ⟨h7,l19⟩ := l7.taken (j:=19) e ex7
    let final := redirect c.base 7 19 m7
    have r7 : Recorded c (event c.base 7) m7 final := h7.recorded rfl
    refine ⟨final, r0 ( r1 ( r2 ( r3 ( r4 ( r5 ( r6 ( r7 ( .done _)))))))),by rwa [if_neg side],?_,?_,?_,?_,rfl⟩
    all_goals simp (disch := decide) only [final,redirected,m7,m6,a5,m5,advance_known,advance_other,store_other,p4,a5,v3,m4]
end Libp2p.StreamPropose.RISCV64
