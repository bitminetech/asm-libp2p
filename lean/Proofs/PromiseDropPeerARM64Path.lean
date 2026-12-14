import Proofs.PromiseDropPeerARM64Steps
import Models.PromiseDropPeerARM64Contract
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.PromiseDropPeer.ARM64
open Arm64
open Libp2p.SeenDelivered.ARM64 (load write)
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 5000

def roll (s : State) : List Nat → State
  | [] => s
  | i :: rest => roll (stepEffect s i) rest

@[simp] private theorem read_write_gpr (s : State) (x y : BitVec 5) (value : Word) :
    (s.writeReg64 (.gpr x) value).readReg64 (.gpr y) =
      if x = y ∧ x ≠ 31#5 then value else s.readReg64 (.gpr y) := by
  by_cases eq : x = y
  · subst y
    by_cases z : x = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, z]
  · have ne : y ≠ x := Ne.symm eq
    by_cases z : x = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, eq, ne, z]

@[simp] private theorem read_advance (s : State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl
@[simp] private theorem read_flags (s : State) (r : Reg) (v : PState) :
    (s.setPState v).readReg64 r = s.readReg64 r := rfl
@[simp] private theorem read_pc (s : State) (r : Reg) (v : Word) :
    (s.setPC v).readReg64 r = s.readReg64 r := rfl
@[simp] private theorem pc_advance (s : State) : s.advancePC.pc = s.pc + 4#64 := rfl
@[simp] private theorem pc_flags (s : State) (v : PState) : (s.setPState v).pc = s.pc := rfl
@[simp] private theorem pc_set (s : State) (v : Word) : (s.setPC v).pc = v := rfl
@[simp] private theorem pc_gpr (s : State) (i : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr i) v).pc = s.pc := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem mem_advance (s : State) : s.advancePC.mem = s.mem := rfl
@[simp] private theorem mem_flags (s : State) (v : PState) : (s.setPState v).mem = s.mem := rfl
@[simp] private theorem mem_set (s : State) (v : Word) : (s.setPC v).mem = s.mem := rfl
@[simp] private theorem mem_gpr (s : State) (i : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr i) v).mem = s.mem := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem status_advance (s : State) : s.advancePC.status = s.status := rfl
@[simp] private theorem status_flags (s : State) (v : PState) : (s.setPState v).status = s.status := rfl
@[simp] private theorem status_set (s : State) (v : Word) : (s.setPC v).status = s.status := rfl
@[simp] private theorem status_gpr (s : State) (i : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr i) v).status = s.status := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem flags_advance (s : State) : s.advancePC.pstate = s.pstate := rfl
@[simp] private theorem pstate_set (s : State) (v : PState) : (s.setPState v).pstate = v := rfl

def Located (base : Word) (s : State) : List Nat → Prop
  | [] => True
  | i :: tail =>
    i < instructions.length ∧ s.pc = base + BitVec.ofNat 64 (4 * i) ∧
    permitted s instructions[i]! ∧ HasImage base s.mem ∧ s.status = .Running ∧
    Located base (stepEffect s i) tail

theorem Located.retirement {base : Word} {s : State} {path : List Nat}
    (h : Located base s path) :
    VarintLength.ARM64.StepsN (program base) path.length s (roll s path) := by
  induction path generalizing s with
  | nil => exact .refl _
  | cons i path ih =>
    obtain ⟨within, pc, permit, image, running, rest⟩ := h
    have wordBound : i < words.length := within
    have fetched := fetch_instruction image ⟨i, wordBound⟩
    have effect := instruction_effect base ⟨i, within⟩ s
    rw [getElem!_pos instructions i within] at permit
    have step : (program base).evalInst instructions[i] s = stepEffect s i := effect permit
    exact .step (.exec running (by simpa only [pc] using fetched))
      (by rw [step]; exact ih rest)

theorem roll_append (s : State) (front back : List Nat) :
    roll s (front ++ back) = roll (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i front ih => exact ih _

theorem Located.append {base : Word} {s : State} {front back : List Nat}
    (left : Located base s front) (right : Located base (roll s front) back) :
    Located base s (front ++ back) := by
  induction front generalizing s with
  | nil => exact right
  | cons i front ih =>
    obtain ⟨bound, pc, permit, image, live, next⟩ := left
    exact ⟨bound, pc, permit, image, live, ih next right⟩

private theorem store_image {base p : Word} {m : Memory} (v : Word)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 15) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 p v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := VarintLength.ARM64.write64_outside m p
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) at h0
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) at h1
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) at h2
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨aligned, by simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

@[simp] private theorem mem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
@[simp] private theorem status_mem (s : State) (m : Memory) : (s.setMem m).status = s.status := rfl
@[simp] private theorem read_mem (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

def observePath (s : State) : List Nat → List Observation
  | [] => []
  | site :: path =>
    (s.pc, accesses s instructions[site]!) :: observePath (stepEffect s site) path

theorem observe_append (s : State) (front back : List Nat) :
    observePath s (front ++ back) = observePath s front ++ observePath (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observePath, roll, ih]

theorem Located.observed {base : Word} {s : State} {path : List Nat}
    (h : Located base s path) : ObservedRun base s (observePath s path) (roll s path) := by
  induction path generalizing s with
  | nil => exact .done _
  | cons i path ih =>
    obtain ⟨inside, pc, permit, image, running, rest⟩ := h
    have wordBound : i < words.length := inside
    have fetched := fetch_instruction image ⟨i, wordBound⟩
    rw [getElem!_pos instructions i inside] at permit
    simp only [observePath, roll, getElem!_pos instructions i inside]
    have effect := instruction_effect base ⟨i, inside⟩ s permit
    apply ObservedRun.next (ObservedStep.retire ⟨i, inside⟩ running (by simpa only [pc] using fetched) permit)
    rw [effect]
    exact ih rest

@[simp] private theorem pc_mem (s : State) (memory : Memory) :
    (s.setMem memory).pc = s.pc := rfl


def scanSites (matchPeer : Bool) : List Nat :=
  if matchPeer then [5,6,7,8,9,10,11,12] else [5,6,7,8,10,11,12]

theorem iteration (base : Word) (s : State) (length : Nat)
    (pc : s.pc = base + 20) (running : s.status = .Running)
    (image : HasImage base s.mem)
    (counter : s.readReg64 .x2 = BitVec.ofNat 64 (length + 1))
    (countBound : length + 1 < 2^64)
    (readable : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (writeable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (sentinel : s.readReg64 .x3 = vacant)
    (disjoint : ∀ (i : Fin 15) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    let matched := s.mem.read64 (s.readReg64 .x1) == s.readReg64 .x5
    let p := scanSites matched
    let t := roll s p
    Located base s p ∧ t.pc = base + 20 ∧ t.status = .Running ∧
      t.readReg64 .x1 = s.readReg64 .x1 + 56 ∧ t.readReg64 .x2 = BitVec.ofNat 64 length ∧
      t.readReg64 .x3 = vacant ∧ t.readReg64 .x5 = s.readReg64 .x5 ∧
      t.readReg64 .lr = s.readReg64 .lr ∧
      t.mem = (if matched then s.mem.write64 (s.readReg64 .x1) vacant else s.mem) := by
  have nz : s.readReg64 .x2 ≠ 0#64 := by
    intro e
    have n := congrArg BitVec.toNat (counter.symm.trans e)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt countBound] at n
    omega
  have next : s.readReg64 .x2 - 1#64 = BitVec.ofNat 64 length := by
    rw [counter, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have post := store_image vacant image disjoint
  change s.readReg64 (.gpr 2#5) ≠ 0#64 at nz
  change s.readReg64 (.gpr 2#5) - 1#64 = _ at next
  change s.mem.canRead (s.readReg64 (.gpr 1#5)) 8 = true at readable
  change s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true at writeable
  change s.readReg64 (.gpr 3#5) = vacant at sentinel
  by_cases e : s.mem.read64 (s.readReg64 (.gpr 1#5)) = s.readReg64 (.gpr 5#5) <;>
    simp [e, scanSites, Located, roll, stepEffect, permitted, evalAddrMode, load, write,
      instructions, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.lr,
      pc, running, image, post, ShellSize.ARM64.compare_zero, nz, next, readable, writeable,
      sentinel, SeenDelivered.ARM64.permitted, BitVec.add_assoc]


theorem iteration_trace (base : Word) (s : State)
    (pc : s.pc = base + 20) (nz : s.readReg64 .x2 ≠ 0#64) :
    let cursor := s.readReg64 .x1
    let matched := s.mem.read64 cursor == s.readReg64 .x5
    observePath s (scanSites matched) =
      [event base 5, event base 6 [.read cursor 8], event base 7, event base 8] ++
      (if matched then [event base 9 [.write cursor 8]] else []) ++
      [event base 10, event base 11, event base 12] := by
  change s.readReg64 (.gpr 2#5) ≠ 0#64 at nz
  by_cases e : s.mem.read64 (s.readReg64 (.gpr 1#5)) = s.readReg64 (.gpr 5#5) <;>
    simp [e, scanSites, observePath, accesses, event, roll, stepEffect, evalAddrMode,
      load, write, instructions, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5,
      pc, nz, ShellSize.ARM64.compare_zero, BitVec.add_assoc]

private theorem write_perms (m : Memory) (p q v : Word)
    (apart : ∀ j k : Fin 8, q + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    (m.write64 p v).canRead q 8 = m.canRead q 8 ∧
      (m.write64 p v).canWrite q 8 = m.canWrite q 8 := by
  have h (k : Fin 8) := fun (mem : Memory) (byte : BitVec 8) =>
    VarintLength.ARM64.canRead_patch mem q (p + BitVec.ofNat 64 k.val) byte (fun j => apart j k)
  constructor
  · unfold Memory.write64
    rw [show ∀ (mem : Memory) (byte : BitVec 8), (mem.write8 (p + 7#64) byte).canRead q 8 =
      mem.canRead q 8 from h 7]
    rw [show ∀ (mem : Memory) (byte : BitVec 8), (mem.write8 (p + 6#64) byte).canRead q 8 =
      mem.canRead q 8 from h 6]
    rw [show ∀ (mem : Memory) (byte : BitVec 8), (mem.write8 (p + 5#64) byte).canRead q 8 =
      mem.canRead q 8 from h 5]
    rw [show ∀ (mem : Memory) (byte : BitVec 8), (mem.write8 (p + 4#64) byte).canRead q 8 =
      mem.canRead q 8 from h 4]
    rw [show ∀ (mem : Memory) (byte : BitVec 8), (mem.write8 (p + 3#64) byte).canRead q 8 =
      mem.canRead q 8 from h 3]
    rw [show ∀ (mem : Memory) (byte : BitVec 8), (mem.write8 (p + 2#64) byte).canRead q 8 =
      mem.canRead q 8 from h 2]
    rw [show ∀ (mem : Memory) (byte : BitVec 8), (mem.write8 (p + 1#64) byte).canRead q 8 =
      mem.canRead q 8 from h 1]
    rw [show ∀ (mem : Memory) (byte : BitVec 8), (mem.write8 (p + 0#64) byte).canRead q 8 =
      mem.canRead q 8 from h 0]
  · simp only [Memory.write64, Memory.canWrite, VarintLength.ARM64.write8_allPerm]

def RowsApart (cursor : Word) (n : Nat) : Prop :=
  ∀ left right, left < right → right < n → ∀ j k : Fin 8,
    record cursor right + BitVec.ofNat 64 j.val ≠ record cursor left + BitVec.ofNat 64 k.val

private theorem record_next (p : Word) (n : Nat) :
    record (p + 56) n = record p (n + 1) := by
  rw [record_succ]
  simp only [record, BitVec.add_assoc]
  congr 1
  exact BitVec.add_comm _ _

theorem scan_complete (base : Word) (original : Memory) (s : State) (n : Nat)
    (pc : s.pc = base + 20) (live : s.status = .Running)
    (image : HasImage base s.mem)
    (count : s.readReg64 .x2 = BitVec.ofNat 64 n) (fit : n < 2^64)
    (sentinel : s.readReg64 .x3 = vacant)
    (grant : ScanGrant base (s.readReg64 .x1) n s.mem)
    (separate : RowsApart (s.readReg64 .x1) n)
    (same : RowsSame original s.mem (s.readReg64 .x1) n) :
    ∃ path, Located base s path ∧
      (roll s path).pc = s.readReg64 .lr ∧ (roll s path).readReg64 .x0 = 0#64 ∧
      observePath s path = scanTrace original base (s.readReg64 .x5) (s.readReg64 .x1) n ∧
      (roll s path).mem = sweep original (s.readReg64 .x5) (s.readReg64 .x1) n s.mem ∧
      path.length ≤ 8 * n + 3 := by
  induction n generalizing s with
  | zero =>
    have zero : s.readReg64 (.gpr 2#5) = 0#64 := count
    refine ⟨[5, 13, 14], ?_, ?_, ?_, ?_, ?_, by decide⟩ <;>
      simp [Located, roll, stepEffect, permitted, instructions, write, Reg.x0,
        Reg.x2, Reg.lr, pc, zero, live, image, sweep, observePath, scanTrace, event, accesses, BitVec.add_assoc]
  | succ n ih =>
    have here := grant 0 (Nat.zero_lt_succ n)
    change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true ∧ _ at here
    simp only [BitVec.add_zero, record, Nat.zero_mul, Nat.mul_zero] at here
    let matched := s.mem.read64 (s.readReg64 .x1) == s.readReg64 .x5
    let front := scanSites matched
    let t := roll s front
    obtain ⟨located, tpc, tlive, cursor, tcount, tsentinel, key, link, memory⟩ :=
      iteration base s n pc live image count fit here.1 here.2.1 sentinel here.2.2
    have timage : HasImage base t.mem := by
      change t.mem = _ at memory
      rw [memory]
      cases h : matched
      · simpa [matched, h] using image
      · simpa [matched, h] using store_image vacant image here.2.2
    have tgrant : ScanGrant base (t.readReg64 .x1) n t.mem := by
      intro row bound
      have source := grant (row + 1) (by omega)
      change t.readReg64 .x1 = _ at cursor
      change t.mem = _ at memory
      dsimp only
      rw [cursor, record_next, memory]
      obtain ⟨readable, writeable, apart⟩ := source
      have distant (j k : Fin 8) : record (s.readReg64 .x1) (row + 1) + BitVec.ofNat 64 j.val ≠
          s.readReg64 .x1 + BitVec.ofNat 64 k.val := by
        have h := separate 0 (row + 1) (by omega) (by omega) j k
        have zero : record (s.readReg64 .x1) 0 = s.readReg64 .x1 := by simp [record]
        rwa [zero] at h
      refine ⟨?_, ?_, apart⟩
      · split
        · rw [(write_perms s.mem (s.readReg64 .x1) (record (s.readReg64 .x1) (row + 1)) vacant distant).1]; exact readable
        · exact readable
      · split
        · rw [(write_perms s.mem (s.readReg64 .x1) (record (s.readReg64 .x1) (row + 1)) vacant distant).2]; exact writeable
        · exact writeable
    have tseparate : RowsApart (t.readReg64 .x1) n := by
      intro left right ordered before j k
      change t.readReg64 .x1 = _ at cursor
      rw [cursor, record_next, record_next]
      exact separate (left + 1) (right + 1) (by omega) (by omega) j k
    have tsame : RowsSame original t.mem (t.readReg64 .x1) n := by
      intro row before
      change t.readReg64 .x1 = _ at cursor
      change t.mem = _ at memory
      rw [cursor, record_next, memory]
      split
      · rw [VarintLength.ARM64.read64_write64_disjoint]
        · exact same (row + 1) (by omega)
        · intro j k
          have h := separate 0 (row + 1) (by omega) (by omega) j k
          have zero : record (s.readReg64 .x1) 0 = s.readReg64 .x1 := by simp [record]
          rwa [zero] at h
      · exact same (row + 1) (by omega)
    obtain ⟨back, follows, returnPC, status, trace, final, backBound⟩ :=
      ih t tpc tlive timage tcount (by omega) tsentinel tgrant tseparate tsame
    refine ⟨front ++ back, located.append follows, ?_, ?_, ?_, ?_, ?_⟩
    · rw [roll_append, returnPC]
      exact link
    · rw [roll_append]
      exact status
    · have nz : s.readReg64 .x2 ≠ 0#64 := by
        intro e
        have h := congrArg BitVec.toNat (count.symm.trans e)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at h
        omega
      change t.readReg64 .x1 = _ at cursor
      change t.readReg64 .x5 = _ at key
      change observePath t back = _ at trace
      have h : s.mem.read64 (s.readReg64 .x1) = original.read64 (s.readReg64 .x1) := by
        simpa [record] using same 0 (Nat.zero_lt_succ n)
      rw [observe_append, iteration_trace base s pc nz, trace, cursor, key, h]
      simp [scanTrace, recordBytes, List.append_assoc]
    · rw [roll_append, final]
      change t.readReg64 .x1 = _ at cursor
      change t.mem = _ at memory
      change t.readReg64 .x5 = _ at key
      have h : s.mem.read64 (s.readReg64 .x1) = original.read64 (s.readReg64 .x1) := by
        simpa [record] using same 0 (Nat.zero_lt_succ n)
      rw [cursor, memory, key, h]
      simp [sweep, recordBytes]
    · have frontBound : front.length ≤ 8 := by
        dsimp only [front, scanSites]
        split <;> decide
      simp only [List.length_append]
      omega

theorem enter (base : Word) (s : State)
    (pc : s.pc = base) (live : s.status = .Running) (image : HasImage base s.mem)
    (query : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (header : s.mem.canRead (s.readReg64 .x0 + 1440) 8 = true) :
    let front := [0,1,2,3,4]
    let t := roll s front
    Located base s front ∧
      t.pc = base + 20 ∧ t.status = .Running ∧ t.mem = s.mem ∧
      t.readReg64 .x1 = s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 1440) ∧
      t.readReg64 .x2 = BitVec.ofNat 64 capacity ∧
      t.readReg64 .x3 = vacant ∧ t.readReg64 .x5 = s.mem.read64 (s.readReg64 .x1) ∧
      t.readReg64 .lr = s.readReg64 .lr ∧
      observePath s front = entryTrace base (s.readReg64 .x0) (s.readReg64 .x1) := by
  change s.mem.canRead (s.readReg64 (.gpr 1#5)) 8 = true at query
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + 1440#64) 8 = true at header
  simp [Located, stepEffect, permitted, SeenDelivered.ARM64.permitted, instructions,
    Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x5, Reg.lr, roll, evalAddrMode,
    load, write, pc, live, image, query, header, capacity, observePath, accesses,
    entryTrace, event, BitVec.add_assoc]

open VarintLength.ARM64 (ambient)

private theorem no_callee_reg (s : State) (i : Nat) (r : BitVec 5)
    (saved : r ∉ ([0, 1, 2, 3, 4, 5] : List (BitVec 5))) :
    (stepEffect s i).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at saved
  change r ≠ 0#5 ∧ r ≠ 1#5 ∧ r ≠ 2#5 ∧ r ≠ 3#5 ∧ r ≠ 4#5 ∧ r ≠ 5#5 at saved
  unfold stepEffect
  split <;> try split
  all_goals simp [load, write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, State.advancePC, State.setPC, State.setPState,
    State.setMem, State.readReg64, State.writeReg64, RegFile.write, RegFile.read, *,
    saved.1, saved.2.1, saved.2.2.1, saved.2.2.2.1,
    saved.2.2.2.2.1, saved.2.2.2.2.2]

private theorem ambient_reg (s : State) (r : BitVec 5) (value : Word) :
    ambient (s.writeReg64 (.gpr r) value) = ambient s := by
  by_cases zr : r = 31#5 <;> simp [ambient, State.writeReg64, zr]

private theorem ambient_step (s : State) (i : Nat) : ambient (stepEffect s i) = ambient s := by
  have adv (st : State) : ambient st.advancePC = ambient st := rfl
  have pc (st : State) (v : Word) : ambient (st.setPC v) = ambient st := rfl
  have flags (st : State) (v : PState) : ambient (st.setPState v) = ambient st := rfl
  have memory (st : State) (v : Memory) : ambient (st.setMem v) = ambient st := rfl
  unfold stepEffect
  split <;> try split
  all_goals simp [load, write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5,
    adv, pc, flags, memory, ambient_reg]

theorem abi_roll (s : State) (path : List Nat) :
    ambient (roll s path) = ambient s ∧
    ∀ r : BitVec 5, r ∉ ([0, 1, 2, 3, 4, 5] : List (BitVec 5)) →
      (roll s path).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction path generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons i path ih =>
    exact ⟨(ih _).1.trans (ambient_step s i), fun r saved =>
      ((ih _).2 r saved).trans (no_callee_reg s i r saved)⟩

end Libp2p.PromiseDropPeer.ARM64
