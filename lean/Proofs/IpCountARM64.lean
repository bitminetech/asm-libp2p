import Proofs.IpCountARM64Loop

namespace Libp2p.IpCount.ARM64
open Arm64
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
open Libp2p.VarintLength.ARM64 (ambient write64_outside)

def callSites (s : State) (entries : List Entry) : List Nat :=
  setupSites ++ scanSites (readKey s) entries ++ returnSites

private theorem no_callee_reg (s : State) (i : Nat) (r : BitVec 5)
    (saved : r ∉ ([0, 3, 4, 5, 6, 7, 8, 9, 10] : List (BitVec 5))) :
    (stepEffect s i).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at saved
  change r ≠ 0#5 ∧ r ≠ 3#5 ∧ r ≠ 4#5 ∧ r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 8#5 ∧ r ≠ 9#5 ∧ r ≠ 10#5 at saved
  unfold stepEffect
  split <;> try split
  all_goals simp [ARM64.load, ARM64.write, Reg.x0, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.x10, State.advancePC, State.setPC, State.setPState,
    State.setMem, State.readReg64, State.writeReg64, RegFile.write, RegFile.read, *,
    saved.1, saved.2.1, saved.2.2.1, saved.2.2.2.1,
    saved.2.2.2.2.1, saved.2.2.2.2.2.1, saved.2.2.2.2.2.2.1, saved.2.2.2.2.2.2.2.1, saved.2.2.2.2.2.2.2.2]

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
  all_goals simp [ARM64.load, ARM64.write, Reg.x0, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.x10,
    adv, pc, flags, memory, ambient_reg]

theorem abi_roll (s : State) (path : List Nat) :
    ambient (roll s path) = ambient s ∧
    ∀ r : BitVec 5, r ∉ ([0, 3, 4, 5, 6, 7, 8, 9, 10] : List (BitVec 5)) →
      (roll s path).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction path generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons i path ih =>
    exact ⟨(ih _).1.trans (ambient_step s i), fun r saved =>
      ((ih _).2 r saved).trans (no_callee_reg s i r saved)⟩

set_option maxHeartbeats 6000000 in
theorem call_execution {base : Word} {s : State} {extent table : Nat} {entries : List Entry}
    (entry : CallBoundary base s extent table entries) :
    let path := callSites s entries
    let f := roll s path
    Located base s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
      f.mem = s.mem.write64 (s.readReg64 .x2)
        (BitVec.ofNat 64 (reference (readKey s) entries)) ∧
      ambient f = ambient s ∧
      ∀ r : BitVec 5, r ∉ ([0, 3, 4, 5, 6, 7, 8, 9, 10] : List (BitVec 5)) →
        f.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let body := roll s setupSites
  let positions := scanSites (readKey s) entries
  let tail := roll body positions
  have setup := setup_located base s entry.start entry.running entry.code entry.readTableHeader
    entry.readCountHeader entry.readPeer entry.readHigh entry.readFamily
  obtain ⟨bodyPc, bodyMem, bodyLive, stateReg, bodyOut, cursor, count, peer, initial⟩ := setup_effect s
  change loopKey body = _ at peer
  have countUpper : entries.length < 2^64 := by
    have fit := entry.layout.countFits
    change entries.length ≤ 65535 at fit
    omega
  have loaded : TableAt body.mem (body.readReg64 .x0) table entries := by
    simpa only [show body.mem = s.mem from bodyMem,
      show body.readReg64 .x0 = s.readReg64 .x0 from stateReg] using entry.ownsRecords
  obtain ⟨bodyPath, stop, tailMem, tailLive, tailOut, value⟩ :=
    scan_execution base body entries table (by rw [show body.mem = s.mem from bodyMem]; exact entry.code)
      (bodyPc.trans (congrArg (· + 24#64) entry.start)) (bodyLive.trans entry.running) loaded
      (cursor.trans entry.tableHeader) (count.trans entry.countHeader)
      countUpper
  rw [peer] at bodyPath stop tailMem tailLive tailOut value
  have sameOut : tail.readReg64 .x2 = s.readReg64 .x2 := tailOut.trans bodyOut
  have sameMem : tail.mem = s.mem := tailMem.trans bodyMem
  have returnPath := return_located base tail stop tailLive (by rw [sameMem]; exact entry.code)
    (by rw [sameMem, sameOut]; exact entry.writeResult) (by rw [sameOut]; exact entry.separateCode)
  obtain ⟨finalMem, finalPc, finalStatus, _⟩ := return_effect tail
  have preservedReturn : tail.readReg64 .lr = s.readReg64 .lr := by
    have first := (abi_roll s setupSites).2 30 (by decide)
    have second := (abi_roll body positions).2 30 (by decide)
    exact second.trans first
  have endValue : tail.readReg64 .x6 =
      BitVec.ofNat 64 (reference (readKey s) entries) := by
    change tail.readReg64 .x6 = _ at value
    rw [initial, BitVec.zero_add] at value
    exact value
  refine ⟨(setup.append bodyPath).append ?_, ?_, ?_, ?_, (abi_roll _ _).1, (abi_roll _ _).2⟩
  · rw [roll_append]
    exact returnPath
  · simpa only [callSites, roll_append] using finalPc.trans preservedReturn
  · simpa only [callSites, roll_append] using finalStatus
  · change (roll s (callSites s entries)).mem = _
    rw [callSites, roll_append, roll_append]
    exact finalMem.trans (by rw [sameMem, sameOut, endValue])

private theorem scan_size (key : Key) (entries : List Entry) :
    (scanSites key entries).length ≤ 18 * entries.length + 1 := by
  induction entries with
  | nil => simp [scanSites]
  | cons entry tail ih =>
    have segment : (segmentSites key entry).length ≤ 18 := by
      unfold segmentSites
      split <;> (try split) <;> (try split) <;> (try split)
      all_goals decide
    simp only [scanSites, List.length_append, List.length_cons]
    omega

theorem call_size (s : State) (entries : List Entry) :
    (callSites s entries).length ≤ 18 * entries.length + 10 := by
  simp only [callSites, List.length_append, setupSites, returnSites, List.length_cons, List.length_nil]
  have scan := scan_size (readKey s) entries
  omega

theorem call_frame {base : Word} {s : State} {extent table : Nat} {entries : List Entry}
    (entry : CallBoundary base s extent table entries) (address : Word)
    (out : ∀ i : Fin 8, address ≠ s.readReg64 .x2 + BitVec.ofNat 64 i.val) :
    (roll s (callSites s entries)).mem.cells address = s.mem.cells address := by
  rw [(call_execution entry).2.2.2.1]
  exact write64_outside _ _ _ _ out

def observePath (s : State) : List Nat → List Observation
  | [] => []
  | i :: rest => (s.pc, accesses s instructions[i]!) :: observePath (stepEffect s i) rest

theorem Located.observed {base : Word} {s : State} {path : List Nat}
    (located : Located base s path) : ObservedRun base s (observePath s path) (roll s path) := by
  induction path generalizing s with
  | nil => exact .done _
  | cons i rest ih =>
    obtain ⟨bound, pc, grant, image, running, next⟩ := located
    have fetch := fetch_instruction image ⟨i, (show i < words.length from bound)⟩
    have effect := instruction_effect base ⟨i, bound⟩ s
    rw [getElem!_pos instructions i bound] at grant
    have effect := effect grant
    simp only [roll, observePath, getElem!_pos instructions i bound]
    rw [← effect]
    exact .next (.retire ⟨i, bound⟩ running (by simpa only [pc] using fetch) grant)
      (by rw [effect]; exact ih next)

theorem observed_call {base : Word} {s : State} {extent table : Nat} {entries : List Entry}
    (entry : CallBoundary base s extent table entries) :
    ObservedRun base s (observePath s (callSites s entries))
      (roll s (callSites s entries)) :=
  (call_execution entry).1.observed

end Libp2p.IpCount.ARM64
