import Proofs.McDropTailRISCV64Calls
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

def Begun (c : Call) (p : Mapping) (s t : Machine) (i : Fin 26) :=
  Live c p s t i ∧ t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x11 = some c.key ∧ t.mem = (saved c p s).mem

theorem start (e : Boundary c p s) : ∃ t, Segment c.base c.caller s (startTrace c) t ∧
    Begun c p s t (if c.q.used = 0 then 4 else 6) := by
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-32)
    ((prepare_read (by decide)).trans e.stack)
  have adjust : c.stack + (-32 : BitVec 12).signExtend 64 = c.frame := by rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 (c.frame)
  obtain ⟨h0,l1⟩ := l0.writeReg (j:=1) e .x2 (c.frame) rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := h0.recorded rfl
  have link : m1.regs.get? .x1 = some c.caller :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.returnPtr
  have p1 : m1.regs.get? .x2 = some (c.frame) := advance_known _ _ _ _ _ (by decide)
  have ok1 : c.writable (c.frame+24) := .inl (.inr (.inr rfl))
  let m2 := storeAdvanced p c.base 1 m1 (c.frame+24) (c.caller)
  obtain ⟨h1,st2⟩ := l1.store (ptr:=c.frame) (a:=c.frame+24) (word:=c.caller) e
    (.Regidx 1) (.Regidx 2) 24 rfl ok1 (e.access _ (.inr ok1)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p1)) (read_x1 _ _ ((prepare_read (by decide)).trans link))
  have l2 : Live c p s m2 2 :=
    ⟨st2,(savedFrame e).loaded e (fun _ h => .inl (.inl h)),(read_put _ _ _).trans (congrArg some (pc_next c.base 1 2 rfl))⟩
  have r1 : Recorded c (event c.base 1 (some (c.frame+24,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + (24#64),8))) = _
    rw [p1]; rfl
  have rd : loadWord p m2 (count c.state) = word c.q.used := by
    have st : Frame p c.before s m2 := (savedFrame e).weaken (fun _ h => Or.inl h)
    exact (st.wordEq (e.metadataClear _ ⟨rfl,.inr (.inl rfl)⟩ e.countOutside)).trans e.data.1
  have p2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,e.statePtr]
  have ok2 : c.readable (count c.state) 8 := ⟨rfl,.inr (.inl rfl)⟩
  let m3 := advanceRegister c.base 2 m2 .x5 (word c.q.used)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.state) (a:=count c.state) (word:=word c.q.used) e
    (.Regidx 10) (.Regidx 5) 1552 .x5 id rfl ok2 (e.access _ (.inl ok2)).1 rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p2)) rd put5 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (count c.state,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x10).map (fun x => (x + (1552#64),8))) = _
    rw [p2]; rfl
  have val : m3.regs.get? .x5 = some (word c.q.used) := advance_known _ _ _ _ _ (by decide)
  have test := branch3 e l3 val
  dsimp only at test
  by_cases emp : c.q.used = 0
  · rw [if_neg (show ¬word c.q.used ≠ 0 from by simp [emp,word])] at test
    obtain ⟨h3,l4⟩ := l3.fall (j:=4) e rfl test
    let m4 := proceed c.base 3 m3
    have r3 : Recorded c (event c.base 3) m3 m4 := h3.recorded rfl
    rw [if_pos emp]
    refine ⟨m4,(r0 (r1 (r2 (r3 (.done _))))),l4,?_,?_,?_,rfl⟩
    all_goals simp (disch := decide) only [m4,m3,m2,m1,proceeded,advance_other,store_other,advance_known,e.statePtr,e.inputPtr]
  rw [if_pos (show word c.q.used ≠ 0 from (countFacts e.valid emp).1)] at test
  obtain ⟨h3,l6⟩ := l3.taken (j:=6) e test
  let m6 := redirect c.base 3 6 m3
  have r3 : Recorded c (event c.base 3) m3 m6 := h3.recorded rfl
  rw [if_neg emp]
  refine ⟨m6,(r0 (r1 (r2 (r3 (.done _))))),l6,?_,?_,?_,rfl⟩
  all_goals simp (disch := decide) only [m6,m3,m2,m1,redirected,advance_other,store_other,advance_known,e.statePtr,e.inputPtr]

theorem empty (e : Boundary c p s) (emp : c.q.used = 0) :
    ∃ t, Segment c.base c.caller s (emptyTrace c) t ∧ Resume c p s t := by
  obtain ⟨m4,seg,beg⟩ := start e
  rw [if_pos emp] at beg
  obtain ⟨l4,sp,_,_,mem⟩ := beg
  have ex := Observed.RISCV64.execute_addi (prepared c.base 4 m4) _ (.Regidx 0) (.Regidx 10) 0 0 rfl (put10 _ _)
  let m5 := advanceRegister c.base 4 m4 .x10 (0#64)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x10 (0#64) rfl (by decide) rfl ex
  have r4 : Recorded c (event c.base 4) m4 m5 := h4.recorded rfl
  obtain ⟨h5,l23⟩ := l5.taken (j:=23) e (jump5 e l5)
  let m23 := redirect c.base 5 23 m5
  have r5 : Recorded c (event c.base 5) m5 m23 := h5.recorded rfl
  have last : Segment c.base c.caller m4 [event c.base 4,event c.base 5] m23 := r4 (r5 (.done _))
  have eq : m23.mem = (saved c p s).mem := mem
  refine ⟨m23,seg.append last,l23.stable,?_,?_,?_,?_,?_,stored e (.inl (.inr (.inr rfl))) eq⟩
  · exact l23.pc
  · simp (disch := decide) only [m23,m5,redirected,advance_other,sp]
  · simp (disch := decide) only [m23,m5,redirected,advance_known]; rfl
  · rw [result,reference,if_pos emp]; exact mem
  · exact ((savedFrame e).change eq).weaken (fun _ h => .inl (.inl h))

end Libp2p.McDropTail.RISCV64
