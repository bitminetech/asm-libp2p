import Proofs.McSentARM64Steps
import Models.McSentARM64Contract
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.McSent.ARM64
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
    (disjoint : ∀ (i : Fin 23) (j : Fin 4) (k : Fin 8),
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



private theorem quotientBits (initial source : Word) :
    evalBitfield .W64 .UBFM initial source 5 63 = source >>> (5 : Nat) := by
  have mask : BitVec.ofNat 64 (Nat.shiftLeft 1 59 - 1) = 576460752303423487#64 := rfl
  have unsigned : (BitfieldOp.UBFM == .UBFM) = true := rfl
  have signed : (BitfieldOp.UBFM == .SBFM) = false := rfl
  simp [evalBitfield, decodeBitMasks, mask, unsigned, signed]

private theorem shiftBits (peer : Word) :
    evalBitfield .W64 .UBFM (peer &&& 31) (peer &&& 31) 63 62 = bitShift peer := by
  have mask : BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1) = 9223372036854775807#64 := rfl
  have unsigned : (BitfieldOp.UBFM == .UBFM) = true := rfl
  simp [evalBitfield, decodeBitMasks, bitShift, mask, unsigned]

def setupPath : List Nat := [0,1,2,3,4,5]

theorem setupRegisterValues (s : State) :
    let i := input s
    let t := roll s setupPath
    t.readReg64 (.gpr 7#5) = i.limit ∧
    t.readReg64 (.gpr 9#5) = i.out ∧
    t.readReg64 .x4 = i.entry + 80 ∧
    t.readReg64 .x2 = i.peer >>> (5 : Nat) ∧
    t.readReg64 .x3 = bitShift i.peer ∧
    t.mem = i.memory := by
  simp [setupPath, roll, stepEffect, write, input, Input.limit, Input.peer, Reg.x0, Reg.x1,
    Reg.x2, Reg.x3, Reg.x4, quotientBits]
  exact shiftBits _


private theorem setupCounter (s : State) :
    counterAddressOf (roll s setupPath) = (input s).slot := by
  obtain ⟨_, _, state, index, _, _⟩ := setupRegisterValues s
  change ((roll s setupPath).readReg64 .x4 + ((roll s setupPath).readReg64 .x2 <<< (3 : Nat))) = _
  rw [state, index]
  exact counterAddress (input s).entry (input s).peer

private theorem setupLocated {base : Word} {s : State} {bytes peers : Nat}
    (call : CallBoundary base s bytes peers) : Located base s setupPath := by
  have entry := call.entry
  have image := call.image
  have status := call.live
  have query := call.queryRead
  have limit := call.limitRead
  simp only [input] at query limit
  simp [setupPath, Located, stepEffect, write, instructions, permitted, SeenDelivered.ARM64.permitted,
    Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, evalAddrMode, entry, image, status,
    BitVec.add_assoc, query, limit]
  exact limit


@[simp] private theorem pstate_gpr (s : State) (i : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr i) v).pstate = s.pstate := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]

def decisionPath : List Nat := [6,7,8,9,10,11,12,13,14]

private theorem compareConfig (v : Word) :
    (if !(VarintLength.ARM64.compareFlags v 3).c then v else 3) = clamp v := by
  rw [VarintLength.ARM64.compare_carry]
  simp [clamp, BitVec.ult, Nat.not_le]

private theorem extract_shift (word peer : BitVec 64) :
    shift64 word .LSR (bitShift peer).toNat &&& 3 = extractCounter word (bitShift peer) := by
  have n : (bitShift peer).toNat < 64 := by
    have h := shift_bound peer
    simp only [BitVec.ult, decide_eq_true_eq] at h
    change (bitShift peer).toNat < 63 at h
    omega
  simp [shift64, extractCounter, BitVec.ushiftRight_eq', Nat.mod_eq_of_lt n]

set_option maxHeartbeats 1200000 in
theorem decisionState (s : State) (base : Word) (entry : s.pc = base) :
    let i := input s
    let u := roll (roll s setupPath) decisionPath
    u.pc = base + (if i.sends then 60 else 80) ∧
    u.readReg64 .x0 = 0 ∧ u.readReg64 .x5 = i.before ∧
    u.readReg64 .x3 = bitShift i.peer ∧ u.readReg64 (.gpr 9#5) = i.out ∧
    counterAddressOf u = i.slot ∧ u.mem = i.memory ∧ u.status = s.status := by
  dsimp only
  generalize ht : roll s setupPath = t
  obtain ⟨limit, out, state, index, shift, mem⟩ := ht ▸ setupRegisterValues s
  have counter := ht ▸ setupCounter s
  have pc : t.pc = base + 24 := by
    rw [← ht]
    simp [setupPath, roll, write, stepEffect, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4,
      entry, BitVec.add_assoc]
  have live : t.status = s.status := by
    rw [← ht]
    simp [setupPath, roll, write, stepEffect, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4]
  unfold decisionPath
  change t.readReg64 (Reg.gpr 7#5) = _ at limit
  have condition : (VarintLength.ARM64.compareFlags
      (extractCounter ((input s).memory.read64 (input s).slot) (bitShift (input s).peer))
      (clamp (input s).limit)).c = true ↔ ¬(input s).sends := by
    rw [VarintLength.ARM64.compare_carry]
    change decide ((clamp (input s).limit).toNat ≤
        (extractCounter (input s).before (bitShift (input s).peer)).toNat) = true ↔ _
    simp only [decide_eq_true_eq, ← Nat.not_lt, Input.sends, ← room_iff, BitVec.ult]
  have config : (if (VarintLength.ARM64.compareFlags (input s).limit 3#64).c = false
      then (input s).limit else 3#64) = clamp (input s).limit := by
    simpa using compareConfig (input s).limit
  have counterForm : ∀ st : State, counterAddressOf st =
      st.readReg64 (Reg.gpr 4#5) + (st.readReg64 (Reg.gpr 2#5) <<< (3 : Nat)) := fun _ => rfl
  have slotForm : t.readReg64 (Reg.gpr 4#5) + (t.readReg64 (Reg.gpr 2#5) <<< (3 : Nat)) =
      (input s).slot := by simpa only [counterForm] using counter
  generalize hk : roll t [6,7,8,9,10,11,12,13] = k
  have stateK :
      k.pstate = VarintLength.ARM64.compareFlags
        (extractCounter ((input s).memory.read64 (input s).slot) (bitShift (input s).peer))
        (clamp (input s).limit) ∧
      k.pc = base + 56 ∧ k.readReg64 .x0 = 0 ∧
      k.readReg64 .x5 = (input s).before ∧ k.readReg64 .x3 = bitShift (input s).peer ∧
      k.readReg64 (.gpr 9#5) = (input s).out ∧
      k.readReg64 (Reg.gpr 4#5) = t.readReg64 (Reg.gpr 4#5) ∧
      k.readReg64 (Reg.gpr 2#5) = t.readReg64 (Reg.gpr 2#5) ∧
      k.mem = (input s).memory ∧ k.status = s.status := by
    rw [← hk]
    simp [roll, stepEffect, write, load, r, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5,
      Reg.x6, counterForm, slotForm, limit, out, mem, live, shift, config, extract_shift, pc,
      BitVec.add_assoc, Input.before]
    exact congrArg (fun w => VarintLength.ARM64.compareFlags w (clamp (input s).limit)) (extract_shift _ _)
  obtain ⟨flags, pos, ret, word, count, outK, lo, hi, memK, liveK⟩ := stateK
  have branch : roll t [6,7,8,9,10,11,12,13,14] = stepEffect k 14 := by
    rw [show ([6,7,8,9,10,11,12,13,14] : List Nat) = [6,7,8,9,10,11,12,13] ++ [14] by rfl,
      roll_append, hk]
    rfl
  rw [branch]
  by_cases sends : (input s).sends
  · have skip : k.pstate.c = false := by
      rw [Bool.eq_false_iff, flags]
      intro taken
      exact condition.mp taken sends
    simp [stepEffect, skip, pos, ret, word, count, outK, memK, liveK, counterForm, lo, hi, slotForm,
      sends, BitVec.add_assoc]
  · have skip : k.pstate.c = true := by rw [flags, condition]; exact sends
    simp [stepEffect, skip, pos, ret, word, count, outK, memK, liveK, counterForm, lo, hi, slotForm,
      sends, BitVec.add_assoc]


private theorem increment_shift (peer : BitVec 64) :
    shift64 1#64 .LSL (bitShift peer).toNat = 1#64 <<< (bitShift peer).toNat := by
  have n : (bitShift peer).toNat < 64 := by
    have h := shift_bound peer
    simp only [BitVec.ult, decide_eq_true_eq] at h
    change (bitShift peer).toNat < 63 at h
    omega
  simp [shift64, BitVec.shiftLeft_eq', Nat.mod_eq_of_lt n]

def storePath (i : Input) : List Nat := (if i.sends then [15,16,17,18,19] else []) ++ [20,21,22]

theorem storeState {u : State} {i : Input}
    (zero : u.readReg64 .x0 = 0#64) (word : u.readReg64 .x5 = i.before)
    (count : u.readReg64 .x3 = bitShift i.peer) (out : u.readReg64 (.gpr 9#5) = i.out)
    (slot : counterAddressOf u = i.slot) (mem : u.mem = i.memory) :
    let v := roll u (storePath i)
    v.mem = i.finalMemory ∧ v.readReg64 .x0 = 0#64 ∧ v.pc = u.readReg64 .lr ∧
      v.sp = u.sp ∧ v.status = u.status := by
  have counterForm : ∀ st : State, counterAddressOf st =
      st.readReg64 (Reg.gpr 4#5) + (st.readReg64 (Reg.gpr 2#5) <<< (3 : Nat)) := fun _ => rfl
  rw [counterForm] at slot
  have sReg (v : State) (x : BitVec 5) (d : Word) : (v.writeReg64 (.gpr x) d).sp = v.sp := by
    by_cases z : x = 31#5 <;> simp [State.writeReg64, z]
  have spPC (v : State) (p : Word) : (v.setPC p).sp = v.sp := rfl
  have spNext (v : State) : v.advancePC.sp = v.sp := rfl
  have spMem (v : State) (m : Memory) : (v.setMem m).sp = v.sp := rfl
  by_cases sends : i.sends
  · have allows : allowed i.before i.peer i.limit := sends
    simp [storePath, sends, roll, stepEffect, write, r, Reg.x0, Reg.x2, Reg.x3, Reg.x4,
      Reg.x5, Reg.lr, sReg, spPC, spNext, spMem, out, mem, word, count, slot, counterForm, Input.finalMemory,
      Input.stateAfter, Input.result, McSent.result, allows, update_by_add, increment_shift]
  · have denied : ¬allowed i.before i.peer i.limit := sends
    simp [storePath, sends, roll, stepEffect, write, r, Reg.x0, Reg.lr, sReg, spPC, spNext, spMem, zero, out, mem,
      Input.finalMemory, Input.stateAfter, Input.result, McSent.result, denied]


@[simp] private theorem sp_advance (s : State) : s.advancePC.sp = s.sp := rfl
@[simp] private theorem sp_flags (s : State) (v : PState) : (s.setPState v).sp = s.sp := rfl
@[simp] private theorem sp_set (s : State) (v : Word) : (s.setPC v).sp = s.sp := rfl
@[simp] private theorem sp_gpr (s : State) (i : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr i) v).sp = s.sp := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]

theorem decideLocated {base : Word} {s : State} {bytes peers : Nat}
    (entry : CallBoundary base s bytes peers) : Located base (roll s setupPath) decisionPath := by
  generalize ht : roll s setupPath = t
  have pc : t.pc = base + 24 := by
    rw [← ht]
    simp [setupPath, roll, stepEffect, write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4,
      entry.entry, BitVec.add_assoc]
  have live : t.status = .Running := by
    rw [← ht]
    simp [setupPath, roll, stepEffect, write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, entry.live]
  have mem : t.mem = s.mem := (ht ▸ setupRegisterValues s).2.2.2.2.2
  have slot : counterAddressOf t = (input s).slot := ht ▸ setupCounter s
  have readGranted := entry.stateRead
  have readAt : t.mem.canRead (counterAddressOf t) 8 = true := by
    rw [mem, slot]
    exact readGranted
  have image : HasImage base t.mem := by rw [mem]; exact entry.image
  simpa [Located, decisionPath, instructions, permitted, SeenDelivered.ARM64.permitted,
    stepEffect, load, write, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, r, pc, live,
    mem, entry.image, image, counterAddressOf, readAt, BitVec.add_assoc] using readAt

private theorem write64_permission (m : Memory) (a v p : Word) :
    (m.write64 a v).canWrite p 8 = m.canWrite p 8 := by
  simp [Memory.write64, Memory.canWrite, VarintLength.ARM64.write8_allPerm]

private theorem slotByteInEntry {base : Word} {s : State} {bytes peers : Nat}
    (entry : CallBoundary base s bytes peers) (k : Fin 8) :
    Contains (input s).entry bytes ((input s).slot + BitVec.ofNat 64 k.val) := by
  have fit := (offset_fits entry.geometry).2
  refine ⟨⟨counterOffset (input s).peer + k.val, by omega⟩, ?_⟩
  simp [Input.slot, counterPtr, BitVec.ofNat_add, BitVec.add_assoc]


def decisionEnd (s : State) : State := roll (roll s setupPath) decisionPath

theorem storeLocated {base : Word} {s : State} {bytes peers : Nat}
    (entry : CallBoundary base s bytes peers) :
    Located base (decisionEnd s) (storePath (input s)) := by
  let i := input s
  have done := decisionState s base entry.entry
  dsimp only at done
  unfold decisionEnd
  generalize hu : roll (roll s setupPath) decisionPath = u at done ⊢
  obtain ⟨pc, zero, old, count, out, slot, memory, live⟩ := done
  have baseImage : HasImage base u.mem := by rw [memory]; exact entry.image
  have writeSlot : u.mem.canWrite (counterAddressOf u) 8 = true := by
    rw [slot, memory]
    exact entry.stateWrite
  have writeOut : u.mem.canWrite (u.readReg64 (.gpr 9#5)) 8 = true := by
    rw [memory, out]
    exact entry.outWrite
  have imageSlot (v : Word) : HasImage base (u.mem.write64 i.slot v) :=
    store_image v baseImage fun a b c => entry.codeSeparate a b _ (.inl (slotByteInEntry entry c))
  have imageOut (m : Memory) (v : Word) (image : HasImage base m) :
      HasImage base (m.write64 i.out v) :=
    store_image v image fun a b c => entry.codeSeparate a b _ (.inr ⟨c, rfl⟩)
  have counterForm (st : State) : counterAddressOf st =
      st.readReg64 (Reg.gpr 4#5) + (st.readReg64 (Reg.gpr 2#5) <<< (3 : Nat)) := rfl
  rw [counterForm] at slot writeSlot
  change u.pc = base + (if i.sends then 60 else 80) at pc
  change u.mem = s.mem at memory
  change u.readReg64 (Reg.gpr 9#5) = i.out at out
  have outputGrant : u.mem.canWrite i.out 8 = true := by simpa only [out] using writeOut
  by_cases send : i.sends
  · simp [Located, storePath, send, instructions, permitted, SeenDelivered.ARM64.permitted,
      stepEffect, r, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, write, load, evalAddrMode,
      pc, live, entry.live, out, old, count, slot, baseImage, memory, entry.image, imageSlot,
      imageOut, write64_permission, writeSlot, writeOut, outputGrant, BitVec.add_assoc, counterForm, i]
    have stateGrant : s.mem.canWrite
        (u.readReg64 (Reg.gpr 4#5) + extendVal .W64 (u.readReg64 (Reg.gpr 2#5)) .UXTX 3) 8 = true := by
      change s.mem.canWrite (u.readReg64 (Reg.gpr 4#5) + (u.readReg64 (Reg.gpr 2#5) <<< (3 : Nat))) 8 = true
      rw [slot]
      exact entry.stateWrite
    have counterImage (v : Word) : HasImage base (s.mem.write64 (input s).slot v) := by
      rw [← memory]
      exact imageSlot v
    exact ⟨stateGrant, counterImage _, entry.outWrite, counterImage _, imageOut _ _ (counterImage _)⟩
  · simp [Located, storePath, send, instructions, permitted, SeenDelivered.ARM64.permitted,
      stepEffect, r, Reg.x0, write, evalAddrMode, pc, live, entry.live, out, zero, baseImage,
      memory, entry.image, imageOut, writeOut, outputGrant, BitVec.add_assoc, i]
    exact entry.outWrite

theorem fullLocated {base : Word} {s : State} {bytes peers : Nat}
    (entry : CallBoundary base s bytes peers) : Located base s (path (input s)) := by
  change Located base s (setupPath ++ (decisionPath ++ storePath (input s)))
  apply Located.append (setupLocated entry)
  exact Located.append (decideLocated entry) (storeLocated entry)


theorem Located.tracePC {base : Word} {s : State} {path : List Nat}
    (h : Located base s path) :
    (observePath s path).map Prod.fst = path.map (fun site => base + BitVec.ofNat 64 (4 * site)) := by
  induction path generalizing s with
  | nil => rfl
  | cons site path ih =>
    obtain ⟨_, pc, _, _, _, rest⟩ := h
    simp only [observePath, List.map_cons, pc, ih rest]

private def projectAccess (i : Input) (site : Nat) : List Access := (project 0 i site).2

private theorem traceSetup (s : State) :
    (observePath s setupPath).map Prod.snd = setupPath.map (projectAccess (input s)) := by
  simp [observePath, setupPath, stepEffect, instructions, accesses, projectAccess, project,
    evalAddrMode, input, write, r, Reg.x1]

private theorem traceDecision (s : State) :
    (observePath (roll s setupPath) decisionPath).map Prod.snd =
      decisionPath.map (projectAccess (input s)) := by
  generalize ht : roll s setupPath = t
  have slot := ht ▸ setupCounter s
  have address : (evalAddrMode t (.RegOffset .x4 .x2 .UXTX 3)).1 = (input s).slot := slot
  simp [observePath, decisionPath, stepEffect, instructions, accesses, projectAccess, project,
    address]

private theorem traceStore {u : State} {i : Input}
    (out : u.readReg64 (.gpr 9#5) = i.out) (slot : counterAddressOf u = i.slot) :
    (observePath u (storePath i)).map Prod.snd = (storePath i).map (projectAccess i) := by
  have counterForm (st : State) : counterAddressOf st =
      st.readReg64 (Reg.gpr 4#5) + (st.readReg64 (Reg.gpr 2#5) <<< (3 : Nat)) := rfl
  rw [counterForm] at slot
  have extend (v : Word) : extendVal .W64 v .UXTX 3 = v <<< (3 : Nat) := rfl
  by_cases send : i.sends <;>
    simp [observePath, storePath, send, stepEffect, instructions, accesses, projectAccess,
      project, evalAddrMode, write, r, Reg.x0, Reg.x2, Reg.x4, Reg.x5, extend, slot, out]

theorem fullTrace {base : Word} {s : State} {bytes peers : Nat}
    (call : CallBoundary base s bytes peers) : observePath s (path (input s)) = trace base (input s) := by
  have out := (decisionState s base call.entry).2.2.2.2.1
  have slot := (decisionState s base call.entry).2.2.2.2.2.1
  have ds : (observePath s (path (input s))).map Prod.snd =
      (trace base (input s)).map Prod.snd := by
    change (observePath s (setupPath ++ (decisionPath ++ storePath (input s)))).map Prod.snd =
      ((setupPath ++ (decisionPath ++ storePath (input s))).map (project base (input s))).map Prod.snd
    have accessOnly : Prod.snd ∘ project base (input s) = projectAccess (input s) := rfl
    simp [observe_append, traceSetup, traceDecision, traceStore out slot,
      List.map_append, List.map_map, accessOnly]
  have pcs := (fullLocated call).tracePC
  have fs : (observePath s (path (input s))).map Prod.fst =
      (trace base (input s)).map Prod.fst := by
    simp [trace, List.map_map, Function.comp_def, project, pcs]
  generalize observePath s (path (input s)) = lhs at fs ds ⊢
  generalize trace base (input s) = rhs at fs ds ⊢
  induction lhs generalizing rhs with
  | nil =>
      cases rhs <;> simp_all
  | cons x xs ih =>
      cases rhs with
      | nil => simp at fs
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at fs ds
          exact List.cons.injEq _ _ _ _ |>.mpr ⟨Prod.ext fs.1 ds.1, ih ys fs.2 ds.2⟩


private theorem decisionFrame (s : State) :
    (decisionEnd s).sp = s.sp ∧
      (decisionEnd s).readReg64 .lr = s.readReg64 .lr := by
  unfold decisionEnd
  generalize ht : roll s setupPath = t
  have frame : t.sp = s.sp ∧ t.readReg64 .lr = s.readReg64 .lr := by
    rw [← ht]
    simp [setupPath, roll, stepEffect, write, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.lr, r]
  unfold decisionPath
  generalize hk : roll t [6,7,8,9,10,11,12,13] = k
  have subframe : k.sp = t.sp ∧ k.readReg64 .lr = t.readReg64 .lr := by
    rw [← hk]
    simp [roll, stepEffect, write, load, Reg.x0, Reg.x5, Reg.x6, Reg.lr, r]
  rw [show ([6,7,8,9,10,11,12,13,14] : List Nat) = [6,7,8,9,10,11,12,13] ++ [14] by rfl,
    roll_append, hk]
  by_cases take : k.pstate.c = true <;>
    simp [roll, stepEffect, take, subframe.1, subframe.2, frame.1, frame.2]

set_option maxHeartbeats 950000 in
theorem sequential {base : Word} {s : State} {bytes peers : Nat}
    (call : CallBoundary base s bytes peers) :
    let t := roll s (path (input s))
    ObservedRun base s (trace base (input s)) t ∧
      t.mem = (input s).finalMemory ∧ t.readReg64 .x0 = 0#64 ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [← fullTrace call]
    exact (fullLocated call).observed
  · have result := decisionState s base call.entry
    obtain ⟨_, zero, old, count, out, slot, mem, live⟩ := result
    have ran : roll s (path (input s)) = roll (decisionEnd s) (storePath (input s)) := by
      change roll s (setupPath ++ (decisionPath ++ storePath (input s))) = _
      simp [roll_append, decisionEnd]
    have frame := decisionFrame s
    rw [ran]
    obtain ⟨terminalMem, terminalStatus, terminalPC, terminalSP, liveAfter⟩ :=
      storeState (u := decisionEnd s) (i := input s) zero old count out slot mem
    exact ⟨terminalMem, terminalStatus, terminalPC.trans frame.2, terminalSP.trans frame.1,
      liveAfter.trans (live.trans call.live)⟩


private theorem step_frame (s : State) (i : Nat) (reg : BitVec 5)
    (keep : reg ∉ [0#5,1#5,2#5,3#5,4#5,5#5,6#5,7#5,8#5,9#5]) :
    (stepEffect s i).readReg64 (.gpr reg) = s.readReg64 (.gpr reg) ∧
    VarintLength.ARM64.ambient (stepEffect s i) = VarintLength.ARM64.ambient s := by
  have gpr (u : State) (j : BitVec 5) (v : Word) :
      VarintLength.ARM64.ambient (u.writeReg64 (.gpr j) v) = VarintLength.ARM64.ambient u := by
    by_cases zr : j = 31#5 <;> simp [VarintLength.ARM64.ambient, State.writeReg64, zr]
  have mem (u : State) (m : Memory) :
      VarintLength.ARM64.ambient (u.setMem m) = VarintLength.ARM64.ambient u := rfl
  have adv (u : State) :
      VarintLength.ARM64.ambient u.advancePC = VarintLength.ARM64.ambient u := rfl
  have flags (u : State) (p : PState) :
      VarintLength.ARM64.ambient (u.setPState p) = VarintLength.ARM64.ambient u := rfl
  have pc (u : State) (p : Word) :
      VarintLength.ARM64.ambient (u.setPC p) = VarintLength.ARM64.ambient u := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at keep
  unfold stepEffect
  split
  all_goals simp [write, load, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, r,
    mem, adv, flags, pc, gpr, Ne.symm keep.1, Ne.symm keep.2.1, Ne.symm keep.2.2.1,
    Ne.symm keep.2.2.2.1, Ne.symm keep.2.2.2.2.1, Ne.symm keep.2.2.2.2.2.1,
    Ne.symm keep.2.2.2.2.2.2.1, Ne.symm keep.2.2.2.2.2.2.2.1,
    Ne.symm keep.2.2.2.2.2.2.2.2.1, Ne.symm keep.2.2.2.2.2.2.2.2.2]
  split <;> simp [adv, pc]

theorem roll_frame (s : State) (path : List Nat) (reg : BitVec 5)
    (keep : reg ∉ [0#5,1#5,2#5,3#5,4#5,5#5,6#5,7#5,8#5,9#5]) :
    (roll s path).readReg64 (.gpr reg) = s.readReg64 (.gpr reg) ∧
      VarintLength.ARM64.ambient (roll s path) = VarintLength.ARM64.ambient s := by
  induction path generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons i tail ih =>
    have first := step_frame s i reg keep
    have later := ih (stepEffect s i)
    exact ⟨later.1.trans first.1, later.2.trans first.2⟩

end Libp2p.McSent.ARM64
