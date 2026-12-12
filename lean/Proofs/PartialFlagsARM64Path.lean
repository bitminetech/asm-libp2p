import Proofs.PartialFlagsARM64Steps
import Models.PartialFlagsARM64Contract
open Libp2p.SeenDelivered.ARM64 (load write)

namespace Libp2p.PartialFlags.ARM64
open Arm64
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
    (disjoint : ∀ (i : Fin 24) (j : Fin 4) (k : Fin 8),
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

private abbrev finalState (s : State) := roll s (path (input s))

private theorem maskFlags (w : Word) :
    (tstFlags w).z = !negotiated w := by
  change (w &&& 64#64 == 0) = !negotiated w
  cases hb : negotiated w
  · simp [hb, (negotiated_mask w).mp hb]
  · have h : w &&& 64#64 ≠ 0#64 := by
      intro zero
      simpa [hb] using (negotiated_mask w).mpr zero
    simp [hb, h]

private theorem flagsValue (w : Word) :
    evalBitfield .W64 .UBFM w w 3 4 =
      BitVec.ofNat 64 ((if requests w then 1 else 0) + (if supports w then 2 else 0)) :=
  subscription_mask w

private theorem resultOutsideLeaf (base : Word) (s : State) (bytes : Nat)
    (entry : CallBoundary base s bytes) :
    HasImage base (s.mem.write64 (input s).output (input s).result) :=
  store_image _ entry.code (fun i j k => entry.separateCode i j k)

@[simp] private theorem pc_input (s : State) : offset s.pc 0 = s.pc := by
  simp [offset]

private theorem cap (s : State) :
    s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 1328#64) +
      s.mem.read64 (s.readReg64 .x1) * 184#64 + 72#64 = (input s).capabilityAddress := by
  rw [capability_scalar]
  simp [input, Input.peer, Input.peerTable, peerQueryOffset, statePeerTableOffset, offset]

private theorem table (s : State) :
    s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 1360#64) +
    (s.mem.read64 (s.readReg64 .x1 + 8#64) +
      s.mem.read64 (s.readReg64 .x1) * s.mem.read64 (s.readReg64 .x0 + 1352#64)) * 64#64 =
      (input s).subscriptionAddress := by
  rw [subscription_scalar]
  simp [input, Input.peer, Input.topic, Input.topicCount, Input.subscriptionTable, offset,
    peerQueryOffset, topicQueryOffset, stateTopicCountOffset, stateSubscriptionTableOffset,
    BitVec.add_comm (s.mem.read64 (s.readReg64 .x1 + 8#64))]

theorem referenceExecution (base : Word) (s : State) (bytes : Nat)
    (entry : CallBoundary base s bytes) :
    Located base s (path (input s)) ∧
    observePath s (path (input s)) = trace base (input s) ∧
    (finalState s).mem = s.mem.write64 (input s).output (input s).result ∧
    (finalState s).pc = s.readReg64 .lr ∧ (finalState s).readReg64 .x0 = status := by
  have start := entry.start
  have running := entry.running
  have image := entry.code
  have readConfig := entry.readConfig
  have writeable := entry.writeResult
  have postImage := resultOutsideLeaf base s bytes entry
  have capAddress := cap s
  have subAddress := table s
  simp only [input, Reg.x0, Reg.x1, Reg.x2, BitVec.add_assoc] at capAddress subAddress
  simp only [input, offset, stateConfigOffset, Reg.x0] at readConfig
  simp only [input, Reg.x2] at writeable
  by_cases disabled : (input s).enabled = 0#64
  · have cfg : s.mem.read64 (s.readReg64 (.gpr 0#5) + 1216#64) = 0#64 := disabled
    have zero : (input s).result = 0#64 := by simp [Input.result, value, disabled]
    rw [zero] at postImage
    simp only [input, Reg.x2] at postImage
    simp only [trace, finalState, path, if_pos disabled, zero]
    simp [projected, offset, input, stateConfigOffset, status,
      finalState, Located, observePath, roll, instructions, stepEffect, accesses, permitted, SeenDelivered.ARM64.permitted,
      load, write, evalAddrMode, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.lr,
      start, running, image, readConfig, writeable, postImage, cfg, zero, BitVec.add_assoc]
  · have cfg : s.mem.read64 (s.readReg64 (.gpr 0#5) + 1216#64) ≠ 0#64 := disabled
    have rp := entry.readPeer disabled
    have rpt := entry.readPeerTable disabled
    have rc := entry.readCapability disabled
    simp only [input, offset, statePeerTableOffset, Reg.x0, Reg.x1, Reg.x2] at rp rpt rc
    cases negotiatedStatus : negotiated (input s).capability
    · have noSupport : negotiated (s.mem.read64 (input s).capabilityAddress) = false :=
        negotiatedStatus
      simp only [input, Reg.x0, Reg.x1, Reg.x2] at noSupport
      have zero : (input s).result = 0#64 := by
        simp [Input.result, value, negotiatedStatus]
      rw [zero] at postImage
      simp only [input, Reg.x2] at postImage
      simp only [trace, finalState, path, if_neg disabled, negotiatedStatus, Bool.false_eq_true, if_false, zero]
      simp [projected, offset, input, stateConfigOffset, status,
        statePeerTableOffset, finalState, Located, observePath, roll, instructions, stepEffect,
        accesses, permitted, SeenDelivered.ARM64.permitted, load, write, evalAddrMode, Reg.x0, Reg.x1, Reg.x2, Reg.x3,
        Reg.x4, Reg.x5, Reg.lr, start, running, image, readConfig, writeable, postImage,
        cfg, zero, rp, rpt, rc, capAddress, maskFlags, noSupport, negotiatedStatus, BitVec.add_assoc]
    · have yesSupport : negotiated (s.mem.read64 (input s).capabilityAddress) = true :=
        negotiatedStatus
      simp only [input, Reg.x0, Reg.x1, Reg.x2] at yesSupport
      have rt := entry.readTopic disabled negotiatedStatus
      have rtc := entry.readTopicCount disabled negotiatedStatus
      have rst := entry.readSubscriptionTable disabled negotiatedStatus
      have rs := entry.readSubscription disabled negotiatedStatus
      simp only [input, offset, Reg.x0, Reg.x1, Reg.x2, topicQueryOffset,
        stateTopicCountOffset, stateSubscriptionTableOffset] at rt rtc rst rs
      let w := s.mem.read64 (input s).subscriptionAddress
      have result : (input s).result =
          BitVec.ofNat 64 ((if requests w then 1 else 0) + (if supports w then 2 else 0)) := by
        unfold Input.result value
        exact if_pos ⟨disabled, negotiatedStatus⟩
      rw [result] at postImage
      simp only [w, input, Reg.x0, Reg.x1, Reg.x2] at postImage
      simp only [trace, finalState, path, if_neg disabled, negotiatedStatus, if_true, result]
      simp [projected, offset, input, stateConfigOffset, status,
        statePeerTableOffset, stateTopicCountOffset, stateSubscriptionTableOffset,
        topicQueryOffset, finalState, Located, observePath, roll, instructions, stepEffect,
        accesses, permitted, SeenDelivered.ARM64.permitted, load, write, evalAddrMode, Reg.x0, Reg.x1, Reg.x2, Reg.x3,
        Reg.x4, Reg.x5, Reg.lr, start, running, image, readConfig, writeable, postImage,
        cfg, result, rp, rpt, rc, capAddress, subAddress, maskFlags, yesSupport, negotiatedStatus,
        rt, rtc, rst, rs, flagsValue, w, BitVec.add_assoc]
      exact ⟨postImage, rfl⟩
private theorem stepFrame (s : State) (i : Nat) (bound : i < 24) :
    VarintLength.ARM64.ambient (stepEffect s i) = VarintLength.ARM64.ambient s ∧
    ∀ r : BitVec 5, r ∉ [0#5, 3#5, 4#5, 5#5] →
      (stepEffect s i).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · simp only [stepEffect]
      try split
      all_goals rfl
    · intro r outside
      have neq0 : 0#5 ≠ r := fun h => outside (by simp [← h])
      have neq3 : 3#5 ≠ r := fun h => outside (by simp [← h])
      have neq4 : 4#5 ≠ r := fun h => outside (by simp [← h])
      have neq5 : 5#5 ≠ r := fun h => outside (by simp [← h])
      simp only [stepEffect]
      try split
      all_goals simp [load, write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, neq0, neq3, neq4, neq5]

theorem rollFrame (s : State) (p : List Nat) (bound : ∀ i ∈ p, i < 24) :
    VarintLength.ARM64.ambient (roll s p) = VarintLength.ARM64.ambient s ∧
    ∀ r : BitVec 5, r ∉ [0#5, 3#5, 4#5, 5#5] →
      (roll s p).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction p generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons i tail ih =>
    have one := stepFrame s i (bound i (by simp))
    have rest := ih (stepEffect s i) (fun j inside => bound j (by simp [inside]))
    exact ⟨rest.1.trans one.1, fun r preserved => (rest.2 r preserved).trans (one.2 r preserved)⟩

theorem frameFor (s : State) :
    VarintLength.ARM64.ambient (roll s (path (input s))) = VarintLength.ARM64.ambient s ∧
    ∀ r : BitVec 5, r ∉ [0#5, 3#5, 4#5, 5#5] →
      (roll s (path (input s))).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  apply rollFrame
  intro i member
  unfold path at member
  split at member
  · simp at member
    omega
  · split at member <;> simp at member <;> omega

end Libp2p.PartialFlags.ARM64
