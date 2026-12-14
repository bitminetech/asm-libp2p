import Proofs.QResetX86_64Steps
import Proofs.MplexHeaderX86_64

namespace Libp2p.QReset.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

omit placement in
theorem frame_offset (s : Cpu) (i : Nat) :
    frame s + BitVec.ofNat 64 i = slot s (8 + i) := by
  unfold slot
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  change s.regs.rsp - 72#64 = s.regs.rsp - 80#64 + 8#64
  rw [show s.regs.rsp - 80#64 = s.regs.rsp - 72#64 - 8#64 by rw [BitVec.sub_sub]; rfl,
    BitVec.sub_add_cancel]

def spillSlots : List (Fin 10) := [8, 9, 5, 6, 0]

def saved (base : Val) (s : Cpu) (q : Input) (w : Fin 10) : Val :=
  match w.val with
  | 8 => s.regs.rdi
  | 9 => q.stream
  | 5 => kind
  | 6 => BitVec.ofNat 64 size
  | _ => resume base

def spill (base : Val) (s : Cpu) (q : Input) (m : Mem) (w : Fin 10) : Mem :=
  m.writeSize .q (slot s (8 * w.val)) (saved base s q w)

def spent (base : Val) (s : Cpu) (q : Input) (n : Nat) : Mem :=
  (spillSlots.take n).foldl (spill base s q) s.mem

omit placement in
theorem spent_full (base : Val) (s : Cpu) (q : Input) :
    spent base s q 5 = stackWrites base s q s.mem := rfl

omit placement in
theorem spills_agree (base : Val) (s : Cpu) (q : Input) (m : Mem) (words : List (Fin 10))
    {p : Val} {n : Nat} (away : Disjoint p n (stack s) 88) :
    Agree (words.foldl (spill base s q) m) m p n := by
  induction words generalizing m with
  | nil => exact fun _ _ => rfl
  | cons w ws ih =>
    have bound : 8 * w.val + 8 ≤ 88 := by have := w.isLt; omega
    have first : Agree (spill base s q m w) m p n :=
      Agree.writeWord (fun _ _ => rfl) (fun a data localWord =>
        away a data (subspan (offset := 8 * w.val) bound localWord))
    exact fun a h => (ih _ a h).trans (first a h)

omit placement in
theorem spent_agree (base : Val) (s : Cpu) (q : Input) (k : Nat) {p : Val} {n : Nat}
    (away : Disjoint p n (stack s) 88) : Agree (spent base s q k) s.mem p n :=
  spills_agree base s q s.mem _ away

theorem wrapper_agree {base : Val} {a b : Mem} (h : Agree a b base image.length)
    (loaded : HasImage base b) : HasImage base a := by
  unfold HasImage memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i inside
  rw [h _ ⟨i, List.mem_range.mp inside, rfl⟩]

def staged (base : Val) (s : Cpu) (q : Input) (i : Nat) : Cpu :=
  let p := frame s
  let r : Regs := { s.regs with
    rsp := (if i = 0 then s.regs.rsp else if i = 9 then stack s else p)
    rsi := (if i < 2 then s.regs.rsi else if i < 7 then q.stream else slot s 40)
    rdx := (if i < 8 then s.regs.rdx else slot s 56) }
  { s with
    regs := r
    rip := (if i = 9 then leaf base else site base i)
    flags := (if i = 0 then s.flags else Flags.sub .q s.regs.rsp 72 s.flags)
    mem := spent base s q [0, 0, 0, 1, 2, 3, 4, 4, 4, 5][i]! }

theorem staged_zero {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    staged base s q 0 = s := by
  have same : site base 0 = s.rip := by simp [site, offsets, e.pc]
  cases s
  simp [staged, spent, same]

private theorem staged_live {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) (i : Nat) :
    (staged base s q i).ms = none := e.running

private theorem staged_code {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) (i : Nat) :
    HasImage base (staged base s q i).mem :=
  wrapper_agree (spent_agree base s q _ e.wrapperStack) e.wrapper

private theorem relatedPC (base : Val) (s : Cpu) (q : Input) (i : Fin 9) :
    (staged base s q i.val).rip = site base i.val :=
  if_neg (Nat.ne_of_lt i.isLt)

private theorem prefix0 {base : Val} {s : Cpu} {q : Input} (_e : Entry base s q) :
    effect 0 (staged base s q 0) = staged base s q 1 := by
  have f (n : Nat) : frame s + BitVec.ofNat 64 n = slot s (8 + n) := frame_offset s n
  simp [effect, staged, show (0 : Fin 17).val = 0 by rfl,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Regs.set, Value.writeView, QEvent.X86_64.load, QEvent.X86_64.store, site, offsets]
  rfl

private theorem prefix1 {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    effect 1 (staged base s q 1) = staged base s q 2 := by
  have f (n : Nat) : frame s + BitVec.ofNat 64 n = slot s (8 + n) := frame_offset s n
  simp [effect, staged, show (1 : Fin 17).val = 1 by rfl,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Regs.set, Value.writeView, QEvent.X86_64.load, QEvent.X86_64.store, site, offsets]
  simp [staged, site, offsets, BitVec.add_assoc, spent, e.inputWord]

private theorem prefix2 {base : Val} {s : Cpu} {q : Input} (_e : Entry base s q) :
    effect 2 (staged base s q 2) = staged base s q 3 := by
  have f (n : Nat) : frame s + BitVec.ofNat 64 n = slot s (8 + n) := frame_offset s n
  simp [effect, staged, show (2 : Fin 17).val = 2 by rfl,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Regs.set, Value.writeView, QEvent.X86_64.load, QEvent.X86_64.store, site, offsets]
  rw [show frame s + 56#64 = slot s (8 + 56) from f 56]
  simp [staged, site, offsets, spent, spillSlots, spill, saved, kind, size, BitVec.add_assoc]
  rfl

private theorem prefix3 {base : Val} {s : Cpu} {q : Input} (_e : Entry base s q) :
    effect 3 (staged base s q 3) = staged base s q 4 := by
  have f (n : Nat) : frame s + BitVec.ofNat 64 n = slot s (8 + n) := frame_offset s n
  simp [effect, staged, show (3 : Fin 17).val = 3 by rfl,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Regs.set, Value.writeView, QEvent.X86_64.load, QEvent.X86_64.store, site, offsets]
  rw [show frame s + 64#64 = slot s (8 + 64) from f 64]
  simp [staged, site, offsets, spent, spillSlots, spill, saved, kind, size, BitVec.add_assoc]
  rfl

private theorem prefix4 {base : Val} {s : Cpu} {q : Input} (_e : Entry base s q) :
    effect 4 (staged base s q 4) = staged base s q 5 := by
  have f (n : Nat) : frame s + BitVec.ofNat 64 n = slot s (8 + n) := frame_offset s n
  simp [effect, staged, show (4 : Fin 17).val = 4 by rfl,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Regs.set, Value.writeView, QEvent.X86_64.load, QEvent.X86_64.store, site, offsets]
  rw [show frame s + 32#64 = slot s (8 + 32) from f 32]
  simp [staged, site, offsets, spent, spillSlots, spill, saved, kind, size, BitVec.add_assoc]
  rfl

private theorem prefix5 {base : Val} {s : Cpu} {q : Input} (_e : Entry base s q) :
    effect 5 (staged base s q 5) = staged base s q 6 := by
  have f (n : Nat) : frame s + BitVec.ofNat 64 n = slot s (8 + n) := frame_offset s n
  simp [effect, staged, show (5 : Fin 17).val = 5 by rfl,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Regs.set, Value.writeView, QEvent.X86_64.load, QEvent.X86_64.store, site, offsets]
  rw [show frame s + 40#64 = slot s (8 + 40) from f 40]
  simp [staged, site, offsets, spent, spillSlots, spill, saved, kind, size, BitVec.add_assoc]
  rfl

private theorem prefix6 {base : Val} {s : Cpu} {q : Input} (_e : Entry base s q) :
    effect 6 (staged base s q 6) = staged base s q 7 := by
  have f (n : Nat) : frame s + BitVec.ofNat 64 n = slot s (8 + n) := frame_offset s n
  simp [effect, staged, show (6 : Fin 17).val = 6 by rfl,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Regs.set, Value.writeView, QEvent.X86_64.load, QEvent.X86_64.store, site, offsets]
  try simp [staged, site, offsets, BitVec.add_assoc, f]

private theorem prefix7 {base : Val} {s : Cpu} {q : Input} (_e : Entry base s q) :
    effect 7 (staged base s q 7) = staged base s q 8 := by
  have f (n : Nat) : frame s + BitVec.ofNat 64 n = slot s (8 + n) := frame_offset s n
  simp [effect, staged, show (7 : Fin 17).val = 7 by rfl,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Regs.set, Value.writeView, QEvent.X86_64.load, QEvent.X86_64.store, site, offsets]
  try simp [staged, site, offsets, BitVec.add_assoc, f]

private theorem prefix8 {base : Val} {s : Cpu} {q : Input} (_e : Entry base s q) :
    effect 8 (staged base s q 8) = staged base s q 9 := by
  have addr : site base 8 + 5#64 + callDelta = leaf base := by
    change base + 45#64 + 5#64 + callDelta = leaf base
    rw [BitVec.add_assoc base 45#64 5#64]
    exact call_target base
  have f (n : Nat) : frame s + BitVec.ofNat 64 n = slot s (8 + n) := frame_offset s n
  simp [effect, staged, jump, show (8 : Fin 17).val = 8 by rfl,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Regs.set, Value.writeView, QEvent.X86_64.load, QEvent.X86_64.store, site, offsets]
  simp [staged, site, offsets, spent, spillSlots, spill, saved, resume, stack, frame, BitVec.sub_sub, BitVec.add_assoc, leaf, callDelta]
  constructor
  · rw [BitVec.add_comm, BitVec.sub_add_cancel]
  · simp [slot, stack]


def callState (base : Val) (s : Cpu) (q : Input) : Cpu := staged base s q 9

theorem callStateProjection (base : Val) (s : Cpu) (q : Input) :
    (callState base s q).rip = leaf base ∧
    (callState base s q).ms = s.ms ∧
    (callState base s q).regs.rdi = s.regs.rdi ∧
    (callState base s q).regs.rsi = slot s 40 ∧
    (callState base s q).regs.rdx = slot s 56 ∧
    (callState base s q).regs.rsp = stack s ∧
    (callState base s q).mem = spent base s q 5 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem setup0 {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    Step base (staged base s q 0) (staged base s q 1) (site base 0, []) := by
  have live := staged_live e 0
  have pc := relatedPC base s q (0 : Fin 9)
  apply wrapper_step 0 (staged_code e 0) live pc
  · refine (instruction_effect 0 _ live ?_ ?_).trans (prefix0 e)
    · intro impossible
      exact False.elim ((by decide : (0 : Fin 17).val ≠ 8) impossible)
    · intro impossible
      exact False.elim ((by decide : (0 : Fin 17).val ≠ 16) impossible)
  · rfl

private theorem setup1 {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    Step base (staged base s q 1) (staged base s q 2) (site base 1, [(false, s.regs.rsi, 8)]) := by
  have live := staged_live e 1
  have pc := relatedPC base s q (1 : Fin 9)
  apply wrapper_step 1 (staged_code e 1) live pc
  · refine (instruction_effect 1 _ live ?_ ?_).trans (prefix1 e)
    · intro impossible
      exact False.elim ((by decide : (1 : Fin 17).val ≠ 8) impossible)
    · intro impossible
      exact False.elim ((by decide : (1 : Fin 17).val ≠ 16) impossible)
  · simp [show (1 : Fin 17).val = 1 by rfl,
      observed, instructions, sites, setup, staged, QEvent.X86_64.observation,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get, List.getElem_cons_succ, List.getElem_cons_zero]

private theorem setup2 {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    Step base (staged base s q 2) (staged base s q 3) (site base 2, [(true, slot s 64, 8)]) := by
  have live := staged_live e 2
  have pc := relatedPC base s q (2 : Fin 9)
  apply wrapper_step 2 (staged_code e 2) live pc
  · refine (instruction_effect 2 _ live ?_ ?_).trans (prefix2 e)
    · intro impossible
      exact False.elim ((by decide : (2 : Fin 17).val ≠ 8) impossible)
    · intro impossible
      exact False.elim ((by decide : (2 : Fin 17).val ≠ 16) impossible)
  · simp [show (2 : Fin 17).val = 2 by rfl,
      observed, instructions, sites, setup, staged, QEvent.X86_64.observation,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get, List.getElem_cons_succ, List.getElem_cons_zero]
    exact frame_offset s 56

private theorem setup3 {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    Step base (staged base s q 3) (staged base s q 4) (site base 3, [(true, slot s 72, 8)]) := by
  have live := staged_live e 3
  have pc := relatedPC base s q (3 : Fin 9)
  apply wrapper_step 3 (staged_code e 3) live pc
  · refine (instruction_effect 3 _ live ?_ ?_).trans (prefix3 e)
    · intro impossible
      exact False.elim ((by decide : (3 : Fin 17).val ≠ 8) impossible)
    · intro impossible
      exact False.elim ((by decide : (3 : Fin 17).val ≠ 16) impossible)
  · simp [show (3 : Fin 17).val = 3 by rfl,
      observed, instructions, sites, setup, staged, QEvent.X86_64.observation,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get, List.getElem_cons_succ, List.getElem_cons_zero]
    exact frame_offset s 64

private theorem setup4 {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    Step base (staged base s q 4) (staged base s q 5) (site base 4, [(true, slot s 40, 8)]) := by
  have live := staged_live e 4
  have pc := relatedPC base s q (4 : Fin 9)
  apply wrapper_step 4 (staged_code e 4) live pc
  · refine (instruction_effect 4 _ live ?_ ?_).trans (prefix4 e)
    · intro impossible
      exact False.elim ((by decide : (4 : Fin 17).val ≠ 8) impossible)
    · intro impossible
      exact False.elim ((by decide : (4 : Fin 17).val ≠ 16) impossible)
  · simp [show (4 : Fin 17).val = 4 by rfl,
      observed, instructions, sites, setup, staged, QEvent.X86_64.observation,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get, List.getElem_cons_succ, List.getElem_cons_zero]
    exact frame_offset s 32

private theorem setup5 {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    Step base (staged base s q 5) (staged base s q 6) (site base 5, [(true, slot s 48, 8)]) := by
  have live := staged_live e 5
  have pc := relatedPC base s q (5 : Fin 9)
  apply wrapper_step 5 (staged_code e 5) live pc
  · refine (instruction_effect 5 _ live ?_ ?_).trans (prefix5 e)
    · intro impossible
      exact False.elim ((by decide : (5 : Fin 17).val ≠ 8) impossible)
    · intro impossible
      exact False.elim ((by decide : (5 : Fin 17).val ≠ 16) impossible)
  · simp [show (5 : Fin 17).val = 5 by rfl,
      observed, instructions, sites, setup, staged, QEvent.X86_64.observation,
      YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get, List.getElem_cons_succ, List.getElem_cons_zero]
    exact frame_offset s 40

private theorem setup6 {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    Step base (staged base s q 6) (staged base s q 7) (site base 6, []) := by
  have live := staged_live e 6
  have pc := relatedPC base s q (6 : Fin 9)
  apply wrapper_step 6 (staged_code e 6) live pc
  · refine (instruction_effect 6 _ live ?_ ?_).trans (prefix6 e)
    · intro impossible
      exact False.elim ((by decide : (6 : Fin 17).val ≠ 8) impossible)
    · intro impossible
      exact False.elim ((by decide : (6 : Fin 17).val ≠ 16) impossible)
  · rfl

private theorem setup7 {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    Step base (staged base s q 7) (staged base s q 8) (site base 7, []) := by
  have live := staged_live e 7
  have pc := relatedPC base s q (7 : Fin 9)
  apply wrapper_step 7 (staged_code e 7) live pc
  · refine (instruction_effect 7 _ live ?_ ?_).trans (prefix7 e)
    · intro impossible
      exact False.elim ((by decide : (7 : Fin 17).val ≠ 8) impossible)
    · intro impossible
      exact False.elim ((by decide : (7 : Fin 17).val ≠ 16) impossible)
  · rfl

private theorem setup8 {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    Step base (staged base s q 8) (staged base s q 9) (site base 8, [(true, slot s 0, 8)]) := by
  have live := staged_live e 8
  have pc := relatedPC base s q (8 : Fin 9)
  apply wrapper_step 8 (staged_code e 8) live pc
  · refine (instruction_effect 8 _ live ?_ ?_).trans (prefix8 e)
    · intro _
      have addr : site base 8 + 5#64 + callDelta = leaf base := by
        change base + 45#64 + 5#64 + callDelta = leaf base
        rw [BitVec.add_assoc base 45#64 5#64]
        exact call_target base
      exact addr.symm ▸ e.calleeCanonical
    · intro impossible
      exact False.elim ((by decide : (8 : Fin 17).val ≠ 16) impossible)
  · change (site base 8, [(true, frame s - 8#64, 8)]) = _
    have eq : frame s - 8#64 = slot s 0 := by
      simp [frame, stack, slot, BitVec.sub_sub]
    rw [eq]


theorem prefix_run {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    Retires base (setupTrace base s) s (callState base s q) := by
  have first : Step base s (staged base s q 1) (site base 0, []) := staged_zero e ▸ setup0 e
  exact .next first (.next (setup1 e) (.next (setup2 e) (.next (setup3 e)
    (.next (setup4 e) (.next (setup5 e) (.next (setup6 e) (.next (setup7 e)
      (.next (setup8 e) (.done _)))))))))

end Libp2p.QReset.X86_64
