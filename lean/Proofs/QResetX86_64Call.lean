import Proofs.QResetX86_64Setup
import Proofs.QEventX86_64Equal

namespace Libp2p.QReset.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

omit placement in
theorem slot_add (s : Cpu) (i j : Nat) :
    slot s i + BitVec.ofNat 64 j = slot s (i + j) := by
  simp only [slot, BitVec.ofNat_add, BitVec.add_assoc]

omit placement in
theorem slot_nat (s : Cpu) (extent : 80 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64)
    (i : Nat) (bound : i < 88) : (slot s i).toNat = s.regs.rsp.toNat - 80 + i := by
  have small : i < 2^64 := by omega
  have sum : s.regs.rsp.toNat - 80 + i < 2^64 := by omega
  unfold slot stack
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (show 80 ≤ s.regs.rsp.toNat from extent.1)]
  change ((s.regs.rsp.toNat - 80) + i % 2^64) % 2^64 = _
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]

omit placement in
theorem slots_apart (s : Cpu) {a b : Nat} (ha : a + 8 ≤ 88) (hb : b + 8 ≤ 88)
    (dist : a + 8 ≤ b ∨ b + 8 ≤ a) : Disjoint (slot s a) 8 (slot s b) 8 := by
  rintro p ⟨i, hi, ei⟩ ⟨j, hj, ej⟩
  have eq : slot s (a + i) = slot s (b + j) := by rw [← slot_add, ← slot_add, ← ei, ← ej]
  have small₁ : a + i < 2^64 := by omega
  have small₂ : b + j < 2^64 := by omega
  unfold slot at eq
  have equal := congrArg BitVec.toNat ((BitVec.add_right_inj (stack s)).mp eq)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small₁, Nat.mod_eq_of_lt small₂] at equal
  omega

omit placement in
private theorem read_spill (base : Val) (s : Cpu) (q : Input) (m : Mem) (i : Fin 10) :
    (spill base s q m i).readSize .q (slot s (8 * i.val)) = saved base s q i :=
  readSize_writeSize_q _ _ _

omit placement in
theorem spills_read_other (base : Val) (s : Cpu) (q : Input) (m : Mem) (i : Fin 11)
    (words : List (Fin 10)) (apart : ∀ j ∈ words, i.val ≠ j.val) :
    (words.foldl (spill base s q) m).readSize .q (slot s (8 * i.val)) = m.readSize .q (slot s (8 * i.val)) := by
  induction words generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change (ws.foldl (spill base s q) (spill base s q m w)).readSize .q _ = _
    rw [ih _ (fun j h => apart j (List.mem_cons_of_mem _ h))]
    have distinct := apart w List.mem_cons_self
    have separation : 8 * i.val + 8 ≤ 8 * w.val ∨ 8 * w.val + 8 ≤ 8 * i.val := by omega
    exact readWord_disjoint _ _ _ _ (slots_apart s (by have := i.isLt; omega)
      (by have := w.isLt; omega) separation)

section
attribute [local irreducible] Mem.readSize Mem.writeSize

omit placement in
theorem saved_kind (base : Val) (s : Cpu) (q : Input) :
    (spent base s q 5).readSize .q (slot s 40) = kind := by
  let m := ([8, 9] : List (Fin 10)).foldl (spill base s q) s.mem
  let stored := spill base s q m 5
  have rest := spills_read_other base s q stored 5 [6, 0] (by decide +kernel)
  change (([6, 0] : List (Fin 10)).foldl (spill base s q) stored).readSize .q (slot s (8 * (5 : Fin 11).val)) = _
  rw [rest]
  exact read_spill base s q m 5

omit placement in
theorem saved_size (base : Val) (s : Cpu) (q : Input) :
    (spent base s q 5).readSize .q (slot s 48) = BitVec.ofNat 64 size := by
  let m := ([8, 9, 5] : List (Fin 10)).foldl (spill base s q) s.mem
  let stored := spill base s q m 6
  have rest := spills_read_other base s q stored 6 [0] (by decide +kernel)
  change (([0] : List (Fin 10)).foldl (spill base s q) stored).readSize .q (slot s (8 * (6 : Fin 11).val)) = _
  rw [rest]
  exact read_spill base s q m 6

omit placement in
theorem saved_queue (base : Val) (s : Cpu) (q : Input) :
    (spent base s q 5).readSize .q (slot s 64) = s.regs.rdi := by
  let m := ([] : List (Fin 10)).foldl (spill base s q) s.mem
  let stored := spill base s q m 8
  have rest := spills_read_other base s q stored 8 [9,5,6,0] (by decide +kernel)
  change (([9,5,6,0] : List (Fin 10)).foldl (spill base s q) stored).readSize .q (slot s (8 * (8 : Fin 11).val)) = _
  rw [rest]
  exact read_spill base s q m 8

omit placement in
theorem saved_stream (base : Val) (s : Cpu) (q : Input) :
    (spent base s q 5).readSize .q (slot s 72) = q.stream := by
  let m := ([8] : List (Fin 10)).foldl (spill base s q) s.mem
  let stored := spill base s q m 9
  have rest := spills_read_other base s q stored 9 [5,6,0] (by decide +kernel)
  change (([5,6,0] : List (Fin 10)).foldl (spill base s q) stored).readSize .q (slot s (8 * (9 : Fin 11).val)) = _
  rw [rest]
  exact read_spill base s q m 9

omit placement in
theorem saved_return (base : Val) (s : Cpu) (q : Input) :
    (spent base s q 5).readSize .q (slot s 0) = resume base :=
  read_spill base s q (([8, 9, 5, 6] : List (Fin 10)).foldl (spill base s q) s.mem) 0

end

omit placement in
theorem leaf_loaded {base : Val} {m n : Mem}
    (agree : Agree m n base QEvent.X86_64.image.length)
    (loaded : QEvent.X86_64.ImageLoaded base n) : QEvent.X86_64.ImageLoaded base m := by
  unfold QEvent.X86_64.ImageLoaded QEvent.X86_64.memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i within
  rw [agree _ ⟨i, List.mem_range.mp within, rfl⟩]

omit placement in
theorem stack_zero (s : Cpu) : slot s 0 = stack s := by simp [slot]

omit placement in
theorem slot80 (s : Cpu) : slot s 80 = s.regs.rsp := by
  change s.regs.rsp - 80#64 + 80#64 = s.regs.rsp
  exact BitVec.sub_add_cancel _ _

omit placement in
private theorem leaf_offset_bound (i : Nat) (h : i ∈ QEvent.X86_64.offsets) :
    i < QEvent.X86_64.image.length := by
  simp only [QEvent.X86_64.offsets, List.mem_cons, List.not_mem_nil, or_false] at h
  change i < 69
  omega

theorem callee_entry {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    QEvent.X86_64.Entry (leaf base) (callState base s q) (reservation q) := by
  let t := callState base s q
  obtain ⟨pc, running, state, req, out, sp, mem⟩ := callStateProjection base s q
  have saved : t.mem.readSize .q t.regs.rsp = resume base := by
    rw [mem, sp, ← stack_zero]
    exact saved_return base s q
  have inputWord : QEvent.X86_64.inputAddr t = slot s 40 := req
  have outputWord : QEvent.X86_64.outputAddr t = slot s 56 := out
  have aligned (i : Nat) (bound : i < 88) (eight : i % 8 = 0) : (slot s i).toNat % 8 = 0 := by
    rw [slot_nat s e.stackExtent i bound]
    have := e.stackAligned
    have := e.stackExtent.1
    omega
  have extent (i n : Nat) (bound : i < 88) (fit : i+n ≤ 88) : (slot s i).toNat+n ≤ 2^64 := by
    rw [slot_nat s e.stackExtent i bound]
    have := e.stackExtent.1
    have := e.stackExtent.2
    omega
  have queueState (i : Nat) : QEvent.X86_64.stateAddr t i = queue s i := by
    unfold QEvent.X86_64.stateAddr queue
    rw [state]
  have header := e.layout.2.1
  change 24 + q.header.count.toNat ≤ q.header.size.toNat at header
  have queueMem (offset : Nat) (bound : offset + 8 ≤ q.header.size.toNat) :
      (spent base s q 5).readSize .q (queue s offset) = s.mem.readSize .q (queue s offset) := by
    have sep : Disjoint (queue s offset) 8 (stack s) 88 :=
      fun a dat fr => e.stateStack a (subspan (offset := offset) bound dat) fr
    exact (spent_agree base s q 5 sep).readWord
  refine {
    layout := reservation_layout q e.layout
    loaded := mem ▸ leaf_loaded (spent_agree base s q 5 e.leafStack) e.callee
    running := running.trans e.running
    pc := pc
    stateSpan := by rw [state]; exact e.stateExtent
    inputSpan := by rw [inputWord]; exact extent 40 16 (by decide) (by decide)
    outputSpan := by rw [outputWord]; exact extent 56 8 (by decide) (by decide)
    stateAligned := by rw [state]; exact e.stateAligned
    inputAligned := inputWord ▸ aligned 40 (by decide) (by decide)
    outputAligned := outputWord ▸ aligned 56 (by decide) (by decide)
    stackAligned := ?_
    stackCanonical := ?_
    returnCanonical := saved ▸ e.resumeCanonical
    fullCanonical := e.leafFailureCanonical
    returnOutside := ?_
    stateCode := ?_
    stateInput := ?_
    stateStack := ?_
    outputState := ?_
    outputInput := ?_
    outputStack := ?_
    outputCode := ?_
    stateCanonical := by intro i h; rw [queueState]; exact e.stateCanonical i h
    inputCanonical := ?_
    outputCanonical := ?_
    kindWord := by rw [inputWord, mem]; exact saved_kind base s q
    requestWord := by
      rw [inputWord, mem, show slot s 40 + (8 : Val) = slot s 48 from slot_add s 40 8]
      exact saved_size base s q
    sizeWord := by rw [queueState, mem, queueMem 0 (by omega)]; exact e.sizeWord
    countWord := by rw [queueState, mem, queueMem 16 (by omega)]; exact e.countWord }
  · rw [sp, ← stack_zero, slot_nat s e.stackExtent 0 (by decide)]
    have := e.stackAligned
    have := e.stackExtent.1
    omega
  · intro i
    rw [sp]
    have h := e.stackCanonical ⟨i.val, by have := i.isLt; omega⟩
    exact h
  · rw [saved]
    intro off h eq
    exact e.imageSeparate _ ⟨50, by change 50 < 79; decide, rfl⟩ ⟨off, leaf_offset_bound off h, eq⟩
  · rw [state]
    intro i j eq
    exact e.stateLeaf _ ⟨i.val, i.isLt, rfl⟩ ⟨j.val, j.isLt, eq⟩
  · rw [state, inputWord]
    intro i j eq
    exact e.stateStack _ ⟨i.val, i.isLt, rfl⟩
      (subspan (offset := 40) (by decide : 40 + 16 ≤ 88) ⟨j.val, j.isLt, eq⟩)
  · rw [state, sp, ← stack_zero]
    intro i j eq
    exact e.stateStack _ ⟨i.val, i.isLt, rfl⟩
      (subspan (offset := 0) (by decide : 0 + 8 ≤ 88) ⟨j.val, j.isLt, eq⟩)
  · rw [state, outputWord]
    intro i j eq
    exact e.stateStack _ ⟨j.val, j.isLt, eq⟩
      (subspan (offset := 56) (by decide : 56 + 8 ≤ 88) ⟨i.val, i.isLt, rfl⟩)
  · rw [outputWord, inputWord]
    intro i j eq
    rw [slot_add, slot_add] at eq
    have ai := slot_nat s e.stackExtent (56 + i.val) (by have := i.isLt; omega)
    have aj := slot_nat s e.stackExtent (40 + j.val) (by have := j.isLt; omega)
    rw [eq] at ai
    have := i.isLt
    have := j.isLt
    omega
  · rw [outputWord, sp, ← stack_zero]
    intro i j eq
    exact slots_apart s (a := 56) (b := 0) (by decide) (by decide) (by decide) _
      ⟨i.val, i.isLt, rfl⟩ ⟨j.val,j.isLt,eq⟩
  · rw [outputWord]
    intro i j eq
    exact e.leafStack _ ⟨j.val, j.isLt, eq⟩
      (subspan (offset := 56) (by decide : 56 + 8 ≤ 88) ⟨i.val,i.isLt,rfl⟩)
  · intro i
    rw [inputWord, slot_add]
    exact e.stackCanonical ⟨40 + i.val, by have := i.isLt; omega⟩
  · intro i
    rw [outputWord, slot_add]
    exact e.stackCanonical ⟨56 + i.val, by have := i.isLt; omega⟩


theorem append {base : Val} {a b c : Cpu} {head tail : List Event}
    (h : Retires base head a b) (t : Retires base tail b c) :
    Retires base (head ++ tail) a c := by
  induction h with
  | done => exact t
  | next first _ rest => exact .next first (rest t)

private theorem lift_reservation {base : Val} {s t : Cpu} {trace : List Event}
    (run : QEvent.X86_64.Retires (leaf base) trace s t)
    (span : ∀ e ∈ trace, Span (leaf base) QEvent.X86_64.image.length e.1) :
    Retires base trace s t := by
  induction run with
  | done => exact .done _
  | next step rest ih =>
    exact .next (.callee (span _ List.mem_cons_self) step)
      (ih (fun e h => span e (List.mem_cons_of_mem _ h)))

private theorem callee_trace {base : Val} {s : Cpu} {q : Input} :
    QEvent.X86_64.callTrace (leaf base) (callState base s q) (reservation q) = leafTrace base s q := by
  obtain ⟨_, _, state, input, output, stack, _⟩ := callStateProjection base s q
  have kindWord : QEvent.X86_64.inputAddr (callState base s q) = slot s 40 := input
  have sizeWord : slot s 40 + (8 : Val) = slot s 48 := slot_add s 40 8
  have outWord : QEvent.X86_64.outputAddr (callState base s q) = slot s 56 := output
  have ra : (callState base s q).regs.rsp = slot s 0 := stack.trans (stack_zero s).symm
  unfold QEvent.X86_64.callTrace leafTrace
  apply List.map_congr_left
  intro i member
  have range : i < 20 := by
    by_cases enough : (reservation q).enough <;>
      simp [QEvent.X86_64.path, enough, List.mem_append, List.mem_map] at member <;> omega
  unfold QEvent.X86_64.eventAt
  simp only [kindWord, sizeWord, outWord, ra, QEvent.X86_64.stateAddr,
    QEvent.X86_64.appendAddress, state, queue]
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def allocated (base : Val) (s : Cpu) (q : Input) : Mem :=
  QEvent.X86_64.referenceMemory (callState base s q) (reservation q)

omit placement in
theorem status_agrees (q : Input) (layout : QRoom.EventListCapacity q.header) :
    QEvent.status (reservation q) = status q := by
  have eq := reservation_fits q layout
  by_cases h : q.fits
  · simp [QEvent.status, status, h, eq.mpr h]
  · have no : ¬ (reservation q).enough := fun k => h (eq.mp k)
    simp [QEvent.status, status, h, no]

theorem reserve_linked {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    ∃ t, Retires base (leafTrace base s q) (callState base s q) t ∧
      t.regs.rax = status q ∧ t.rip = resume base ∧ t.regs.rsp = frame s ∧ t.ms = none ∧
      t.mem = allocated base s q ∧
      VarintLength.X86_64.ambient t = VarintLength.X86_64.ambient (callState base s q) ∧
      t.oracle.bits = s.oracle.bits ∧
      ∀ r : GPR, ¬ QEvent.X86_64.Clobbers r → t.regs.get r = (callState base s q).regs.get r := by
  obtain ⟨t, run, ret, pc, rsp, live, mem, ambient, bits, known⟩ :=
    QEvent.X86_64.executes (leaf base) (callState base s q) (reservation q) (callee_entry e)
  obtain ⟨_, _, _, _, _, stack, stores⟩ := callStateProjection base s q
  have push : (callState base s q).mem.readSize .q (callState base s q).regs.rsp = resume base := by
    rw [stores, stack, ← stack_zero]
    exact saved_return base s q
  have oldSP : (callState base s q).regs.rsp + 8#64 = frame s := by
    rw [stack, ← stack_zero, slot_add s 0 8]
    simpa only [BitVec.add_zero] using (frame_offset s 0).symm
  have lifted := lift_reservation run (by
    intro ev member
    obtain ⟨i, included, rfl⟩ := List.mem_map.mp member
    have range : i < 20 := by
      by_cases enough : (reservation q).enough <;>
        simp [QEvent.X86_64.path, enough, List.mem_append, List.mem_map] at included <;> omega
    exact ⟨QEvent.X86_64.offsets[i]!, by
      apply leaf_offset_bound
      have iFit : i < QEvent.X86_64.offsets.length := range
      have atOffset : QEvent.X86_64.offsets[i]! = QEvent.X86_64.offsets[i]'iFit := by simp [getElem!_pos, iFit]
      exact atOffset.symm ▸ List.getElem_mem iFit, rfl⟩)
  rw [callee_trace] at lifted
  exact ⟨t, lifted, ret.trans (status_agrees q e.layout), pc.trans push, rsp.trans oldSP,
    live, mem, ambient, bits, known⟩

end Libp2p.QReset.X86_64
