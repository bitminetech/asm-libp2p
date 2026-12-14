import Proofs.QAckedX86_64Frame

namespace Libp2p.QAcked.X86_64

open X86
open MplexHeader (Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open Peer.X86_64 (zeroFinish zero_finish)

variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

omit placement in
theorem slot14 (s : Cpu) : slot s 14 = s.regs.rsp := by
  exact BitVec.sub_add_cancel s.regs.rsp 112#64

omit placement in
private theorem full_mask (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes

omit placement in
theorem pop_word (s : Cpu) (live : s.ms = none) (r : GPR) (len : Nat) (general : r ≠ .rsp) :
    step ⟨.pop .q (.reg r), len⟩ s =
      ({s with regs := (s.regs.set .rsp (s.regs.rsp + 8#64)).set r (s.mem.readSize .q s.regs.rsp)} : Cpu).setRip (s.rip + BitVec.ofNat 64 len) := by
  cases r <;> simp_all [step, Cpu.stopped, Op.lockIllegal, Cpu.popValue, Cpu.readMem,
    Cpu.setReg, Cpu.writeOperand, Cpu.setRip, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
    full_mask]

omit placement in
private theorem spill_cached {base : Val} {s : Cpu} {i j : Fin 15} {m : Mem}
    (apart : i ≠ j) : (spill base s m i).readSize .q (slot s j) = m.readSize .q (slot s j) := by
  unfold spill
  exact Agree.readWord (Agree.writeWord (fun _ _ => rfl) (slots_apart s j i (Ne.symm apart)))

theorem cached {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q)
    (i : Fin 15) (used : 8 ≤ i.val) :
    (referenceMemory base s q).readSize .q (slot s i) =
      match i.val with
      | 8 => s.regs.r15
      | 9 => s.regs.r14
      | 10 => s.regs.r13
      | 11 => s.regs.r12
      | 12 => s.regs.rbp
      | 13 => s.regs.rbx
      | _ => returnPC s := by
  have baseWord : (lookupMemory base s q).readSize .q (slot s i) = (spent base s 8).readSize .q (slot s i) := by
    unfold lookupMemory
    exact Agree.readWord (Agree.writeWord (fun _ _ => rfl) (slots_apart s i 6 (by intro eq; subst i; exact (by decide : ¬8 ≤ (6 : Fin 15).val) used)))
  have source : (referenceMemory base s q).readSize .q (slot s i) = (lookupMemory base s q).readSize .q (slot s i) := by
    by_cases miss : q.result = 0
    · rw [miss_memory base s q miss]
    · rw [hit_memory base s q miss]
      apply Agree.readWord
      apply Agree.writeWord (fun _ _ => rfl)
      exact fun a slotMember flightMember =>
        e.stateFrame a (subspan (flight_fits q miss).1 flightMember) (slot_within i slotMember)
  rw [source, baseWord]
  unfold spent
  have choices : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
    rw [spill_cached (i := 0) (j := 8) (by decide),
      spill_cached (i := 5) (j := 8) (by decide)]
    exact readSize_writeSize_q _ _ _
  · simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
    rw [spill_cached (i := 0) (j := 9) (by decide),
      spill_cached (i := 5) (j := 9) (by decide),
      spill_cached (i := 8) (j := 9) (by decide)]
    exact readSize_writeSize_q _ _ _
  · simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
    rw [spill_cached (i := 0) (j := 10) (by decide),
      spill_cached (i := 5) (j := 10) (by decide),
      spill_cached (i := 8) (j := 10) (by decide),
      spill_cached (i := 9) (j := 10) (by decide)]
    exact readSize_writeSize_q _ _ _
  · simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
    rw [spill_cached (i := 0) (j := 11) (by decide),
      spill_cached (i := 5) (j := 11) (by decide),
      spill_cached (i := 8) (j := 11) (by decide),
      spill_cached (i := 9) (j := 11) (by decide),
      spill_cached (i := 10) (j := 11) (by decide)]
    exact readSize_writeSize_q _ _ _
  · simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
    rw [spill_cached (i := 0) (j := 12) (by decide),
      spill_cached (i := 5) (j := 12) (by decide),
      spill_cached (i := 8) (j := 12) (by decide),
      spill_cached (i := 9) (j := 12) (by decide),
      spill_cached (i := 10) (j := 12) (by decide),
      spill_cached (i := 11) (j := 12) (by decide)]
    exact readSize_writeSize_q _ _ _
  · simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
    rw [spill_cached (i := 0) (j := 13) (by decide),
      spill_cached (i := 5) (j := 13) (by decide),
      spill_cached (i := 8) (j := 13) (by decide),
      spill_cached (i := 9) (j := 13) (by decide),
      spill_cached (i := 10) (j := 13) (by decide),
      spill_cached (i := 11) (j := 13) (by decide),
      spill_cached (i := 12) (j := 13) (by decide)]
    exact readSize_writeSize_q _ _ _
  · simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
    rw [spill_cached (i := 0) (j := 14) (by decide),
      spill_cached (i := 5) (j := 14) (by decide),
      spill_cached (i := 8) (j := 14) (by decide),
      spill_cached (i := 9) (j := 14) (by decide),
      spill_cached (i := 10) (j := 14) (by decide),
      spill_cached (i := 11) (j := 14) (by decide),
      spill_cached (i := 12) (j := 14) (by decide),
      spill_cached (i := 13) (j := 14) (by decide)]
    rw [slot14]
    rfl

def atZero (base : Val) (t : Cpu) : Cpu :=
  (zeroFinish t .rax).setRip (site base 26)

def atRestore (base : Val) (s t : Cpu) : Cpu :=
  let z := atZero base t
  ({z with regs := z.regs.set .rsp (slot s 8), flags := Flags.add .q z.regs.rsp 56#64 z.flags} : Cpu).setRip (site base 27)

def restoreReg (i : Nat) : GPR :=
  match i with
  | 0 => .r15
  | 1 => .r14
  | 2 => .r13
  | 3 => .r12
  | 4 => .rbp
  | _ => .rbx

def restoring (base : Val) (s t : Cpu) : Nat → Cpu
  | 0 => atRestore base s t
  | i+1 =>
    let before := restoring base s t i
    let addr := frame s + BitVec.ofNat 64 (8 * (i+9))
    ({before with regs := (before.regs.set .rsp addr).set (restoreReg i) (s.regs.get (restoreReg i))} : Cpu).setRip (site base (28+i))

def returned (base : Val) (s t : Cpu) : Cpu :=
  let f := restoring base s t 6
  ({f with regs := f.regs.set .rsp (s.regs.rsp + 8#64)} : Cpu).setRip (returnPC s)

omit placement in
private theorem adjust_stack (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 56#64), 4⟩ s =
      ({s with regs := s.regs.set .rsp (s.regs.rsp + 56#64), flags := Flags.add .q s.regs.rsp 56#64 s.flags} : Cpu).setRip (s.rip + 4#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Value.trunc, Size.mask, Regs.get, Regs.set, full_mask,
    Cpu.setFlags, Cpu.setRip, Cpu.setReg, Flags.addResult, Value.writeView]

theorem restore_steps {base : Val} {s t : Cpu} {q : QStreamOf.Lookup}
    (e : Entry base s q) (h : RestoreInput base s t q) :
    Retires base [(site base 25, []), (site base 26, []),
      (site base 27, [(false, slot s 8, 8)]), (site base 28, [(false, slot s 9, 8)]),
      (site base 29, [(false, slot s 10, 8)]), (site base 30, [(false, slot s 11, 8)]),
      (site base 31, [(false, slot s 12, 8)]), (site base 32, [(false, slot s 13, 8)]),
      (site base 33, [(false, slot s 14, 8)])] t (returned base s t) := by
  have im : HasImage base t.mem := h.mem.symm ▸ reference_loaded e
  have start : Retires base [(site base 25, [])] t (atZero base t) := by
    apply one 25 h.live h.pc im
    · refine (zero_finish t h.live .rax).trans ?_
      change (zeroFinish t .rax).setRip (t.rip + 2#64) = _
      rw [h.pc]
      change (zeroFinish t .rax).setRip (base + 87#64 + 2#64) = _
      rw [BitVec.add_assoc]
      rfl
    · change (t.rip, []) = _
      rw [h.pc]
  have adjust : Retires base [(site base 26, [])] (atZero base t) (restoring base s t 0) := by
    apply one 26 (s := atZero base t) h.live rfl im
    · refine (adjust_stack (atZero base t) h.live).trans ?_
      have sp : (atZero base t).regs.rsp + 56#64 = slot s 8 := by
        change t.regs.rsp + 56#64 = _
        rw [h.sp, BitVec.add_assoc]
        rfl
      rw [sp]
      change (({ atZero base t with regs := (atZero base t).regs.set .rsp (slot s 8), flags := Flags.add .q (atZero base t).regs.rsp 56#64 (atZero base t).flags } : Cpu).setRip
        (base + 89#64 + 4#64)) = _
      rw [BitVec.add_assoc]
      rfl
    · rfl
  have pop0 : Retires base [(site base 27, [(false, slot s 8, 8)])]
      (restoring base s t 0) (restoring base s t 1) := by
    let p := restoring base s t 0
    apply one 27 (s := p) h.live rfl im
    · refine (pop_word p h.live .r15 2 (by decide)).trans ?_
      change ({p with regs := (p.regs.set .rsp (slot s 8 + 8#64)).set .r15 (t.mem.readSize .q (slot s 8))} : Cpu).setRip (base + 93#64 + 2#64) = _
      rw [h.mem, cached e 8 (by decide), BitVec.add_assoc]
      unfold slot
      rw [BitVec.add_assoc]
      rfl
    · rfl
  have pop1 : Retires base [(site base 28, [(false, slot s 9, 8)])]
      (restoring base s t 1) (restoring base s t 2) := by
    let p := restoring base s t 1
    apply one 28 (s := p) h.live rfl im
    · refine (pop_word p h.live .r14 2 (by decide)).trans ?_
      change ({p with regs := (p.regs.set .rsp (slot s 9 + 8#64)).set .r14 (t.mem.readSize .q (slot s 9))} : Cpu).setRip (base + 95#64 + 2#64) = _
      rw [h.mem, cached e 9 (by decide), BitVec.add_assoc]
      unfold slot
      rw [BitVec.add_assoc]
      rfl
    · rfl
  have pop2 : Retires base [(site base 29, [(false, slot s 10, 8)])]
      (restoring base s t 2) (restoring base s t 3) := by
    let p := restoring base s t 2
    apply one 29 (s := p) h.live rfl im
    · refine (pop_word p h.live .r13 2 (by decide)).trans ?_
      change ({p with regs := (p.regs.set .rsp (slot s 10 + 8#64)).set .r13 (t.mem.readSize .q (slot s 10))} : Cpu).setRip (base + 97#64 + 2#64) = _
      rw [h.mem, cached e 10 (by decide), BitVec.add_assoc]
      unfold slot
      rw [BitVec.add_assoc]
      rfl
    · rfl
  have pop3 : Retires base [(site base 30, [(false, slot s 11, 8)])]
      (restoring base s t 3) (restoring base s t 4) := by
    let p := restoring base s t 3
    apply one 30 (s := p) h.live rfl im
    · refine (pop_word p h.live .r12 2 (by decide)).trans ?_
      change ({p with regs := (p.regs.set .rsp (slot s 11 + 8#64)).set .r12 (t.mem.readSize .q (slot s 11))} : Cpu).setRip (base + 99#64 + 2#64) = _
      rw [h.mem, cached e 11 (by decide), BitVec.add_assoc]
      unfold slot
      rw [BitVec.add_assoc]
      rfl
    · rfl
  have pop4 : Retires base [(site base 31, [(false, slot s 12, 8)])]
      (restoring base s t 4) (restoring base s t 5) := by
    let p := restoring base s t 4
    apply one 31 (s := p) h.live rfl im
    · refine (pop_word p h.live .rbp 1 (by decide)).trans ?_
      change ({p with regs := (p.regs.set .rsp (slot s 12 + 8#64)).set .rbp (t.mem.readSize .q (slot s 12))} : Cpu).setRip (base + 101#64 + 1#64) = _
      rw [h.mem, cached e 12 (by decide), BitVec.add_assoc]
      unfold slot
      rw [BitVec.add_assoc]
      rfl
    · rfl
  have pop5 : Retires base [(site base 32, [(false, slot s 13, 8)])]
      (restoring base s t 5) (restoring base s t 6) := by
    let p := restoring base s t 5
    apply one 32 (s := p) h.live rfl im
    · refine (pop_word p h.live .rbx 1 (by decide)).trans ?_
      change ({p with regs := (p.regs.set .rsp (slot s 13 + 8#64)).set .rbx (t.mem.readSize .q (slot s 13))} : Cpu).setRip (base + 102#64 + 1#64) = _
      rw [h.mem, cached e 13 (by decide), BitVec.add_assoc]
      unfold slot
      rw [BitVec.add_assoc]
      rfl
    · rfl
  have endWord : (restoring base s t 6).mem.readSize .q (restoring base s t 6).regs.rsp = returnPC s := by
    change t.mem.readSize .q (slot s 14) = _
    rw [h.mem, cached e 14 (by decide)]
  have finish : Retires base [(site base 33, [(false, slot s 14, 8)])]
      (restoring base s t 6) (returned base s t) := by
    let p := restoring base s t 6
    have canonical : canonical (p.mem.readSize .q p.regs.rsp) = true := endWord.symm ▸ e.returnCanonical
    have word : p.mem.readSize .q p.regs.rsp = returnPC s := endWord
    have stack : p.regs.rsp = s.regs.rsp := slot14 s
    apply one 33 (s := p) h.live rfl im
    · change step ⟨.ret, 1⟩ p = _
      simp [step, Cpu.stopped, show p.ms = none from h.live, Op.lockIllegal, Cpu.popValue,
        Cpu.readMem, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Regs.get, Regs.set,
        Value.writeView, Value.trunc, Size.mask, full_mask, canonical, word, stack, returned, show (restoring base s t 6).ms = none from h.live]
      have cachedReturn : p.mem.readSize .q s.regs.rsp = returnPC s := stack ▸ word
      rw [cachedReturn, e.returnCanonical]
      rfl
    · rfl
  exact start.append (adjust.append (pop0.append (pop1.append (pop2.append (pop3.append
    (pop4.append (pop5.append finish)))))))

omit placement in
theorem return_post {base : Val} {s t : Cpu} {q : QStreamOf.Lookup}
    (h : RestoreInput base s t q) :
    let f := returned base s t
    f.rip = returnPC s ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ f.ms = none ∧ f.regs.rax = 0 ∧
      f.mem = referenceMemory base s q ∧ VarintLength.X86_64.ambient f = VarintLength.X86_64.ambient s ∧
      f.oracle.bits = s.oracle.bits ∧
      ∀ r : GPR, r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR) →
        f.regs.get r = s.regs.get r := by
  refine ⟨rfl, rfl, h.live, ?_, h.mem, h.ambient, h.oracle, ?_⟩
  · simp [returned, restoring, atRestore, atZero, zeroFinish, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setReg, restoreReg, Regs.set, Value.writeView, Value.trunc, Size.mask]
  ·
    intro r saved
    simp only [List.mem_cons, List.not_mem_nil, or_false] at saved
    rcases saved with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Libp2p.QAcked.X86_64
