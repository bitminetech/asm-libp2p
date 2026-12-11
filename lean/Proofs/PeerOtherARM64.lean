import Proofs.PeerOtherARM64Loop

namespace Libp2p.PeerOther.ARM64
open Arm64
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
open Libp2p.VarintLength.ARM64 (ambient write64_outside)

def Contains (start : Word) (length : Nat) (p : Word) : Prop :=
  ∃ i : Fin length, p = start + BitVec.ofNat 64 i.val

structure CallBoundary (base : Word) (s : State) (extent table excluded : Nat)
    (entries : List Entry) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 84 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  layout : Geometry (s.readReg64 .x0).toNat extent table entries.length
  excludedInTable : ∃ i < entries.length, excluded = table + i * stride
  ownsRecords : TableAt s.mem (s.readReg64 .x0) table entries
  tableHeader : s.mem.read64 (s.readReg64 .x0 + 1296#64) = BitVec.ofNat 64 table
  countHeader : s.mem.read64 (s.readReg64 .x0 + 1304#64) = BitVec.ofNat 64 entries.length
  readTableHeader : s.mem.canRead (s.readReg64 .x0 + 1296#64) 8 = true
  readCountHeader : s.mem.canRead (s.readReg64 .x0 + 1304#64) 8 = true
  readPeer : s.mem.canRead (s.readReg64 .x1) 8 = true
  readExcluded : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true
  excludeHeader : s.mem.read64 (s.readReg64 .x1 + 8#64) = BitVec.ofNat 64 excluded
  writeResult : s.mem.canWrite (s.readReg64 .x2) 8 = true
  separateCode : ∀ (i : Fin 21) (j : Fin 4) (k : Fin 8),
    base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
      s.readReg64 .x2 + BitVec.ofNat 64 k.val
  resultOutsideState : ∀ k : Fin 8, ¬ Contains (s.readReg64 .x0) extent
    (s.readReg64 .x2 + BitVec.ofNat 64 k.val)
  resultOutsideQuery : ∀ k : Fin 8, ¬ Contains (s.readReg64 .x1) 16
    (s.readReg64 .x2 + BitVec.ofNat 64 k.val)
  resultOutsideReturn : ∀ k : Fin 8, ¬ Contains (s.readReg64 .lr) 4
    (s.readReg64 .x2 + BitVec.ofNat 64 k.val)
  returnOutsideLeaf : ∀ i : Fin 21, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  stateAlignment : (s.readReg64 .x0).toNat % 8 = 0
  queryExtent : (s.readReg64 .x1).toNat + 16 ≤ 2^64
  resultExtent : (s.readReg64 .x2).toNat + 8 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  queryAlignment : (s.readReg64 .x1).toNat % 8 = 0
  resultAlignment : (s.readReg64 .x2).toNat % 8 = 0

def callSites (s : State) (count : Nat) : List Nat :=
  setupSites ++ scanSites (roll s setupSites) count ++ returnSites

private theorem no_callee_reg (s : State) (i : Nat) (r : BitVec 5)
    (saved : r ∉ ([0, 3, 4, 5, 6, 7, 8] : List (BitVec 5))) :
    (stepEffect s i).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at saved
  change r ≠ 0#5 ∧ r ≠ 3#5 ∧ r ≠ 4#5 ∧ r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 8#5 at saved
  unfold stepEffect
  split <;> try split
  all_goals simp [ARM64.load, ARM64.write, Reg.x0, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, State.advancePC, State.setPC, State.setPState,
    State.setMem, State.readReg64, State.writeReg64, RegFile.write, RegFile.read, *,
    saved.1, saved.2.1, saved.2.2.1, saved.2.2.2.1,
    saved.2.2.2.2.1, saved.2.2.2.2.2.1, saved.2.2.2.2.2.2]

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
  all_goals simp [ARM64.load, ARM64.write, Reg.x0, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8,
    adv, pc, flags, memory, ambient_reg]

theorem abi_roll (s : State) (path : List Nat) :
    ambient (roll s path) = ambient s ∧
    ∀ r : BitVec 5, r ∉ ([0, 3, 4, 5, 6, 7, 8] : List (BitVec 5)) →
      (roll s path).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction path generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons i path ih =>
    exact ⟨(ih _).1.trans (ambient_step s i), fun r saved =>
      ((ih _).2 r saved).trans (no_callee_reg s i r saved)⟩

set_option maxHeartbeats 6000000 in
theorem call_execution {base : Word} {s : State} {extent table excluded : Nat} {entries : List Entry}
    (entry : CallBoundary base s extent table excluded entries) :
    let path := callSites s entries.length
    let f := roll s path
    Located base s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
      f.mem = s.mem.write64 (s.readReg64 .x2)
        (BitVec.ofNat 64 (reference (s.mem.read64 (s.readReg64 .x1)) excluded table entries)) ∧
      ambient f = ambient s ∧
      ∀ r : BitVec 5, r ∉ ([0, 3, 4, 5, 6, 7, 8] : List (BitVec 5)) →
        f.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let body := roll s setupSites
  let positions := scanSites body entries.length
  let tail := roll body positions
  have setup := setup_located base s entry.start entry.running entry.code entry.readTableHeader
    entry.readCountHeader entry.readPeer entry.readExcluded
  obtain ⟨bodyPc, bodyMem, bodyLive, stateReg, bodyOut, cursor, count, peer, exclude⟩ := setup_effect s
  have tableUpper : table + entries.length * stride < 2^64 := by
    have fit := entry.layout.tableFits
    have e := entry.layout.endFits
    omega
  have countUpper : entries.length < 2^64 := by
    have fit := entry.layout.countFits
    unfold maxConnectionSlots at fit
    omega
  have excludeUpper : excluded < 2^64 := by
    obtain ⟨i, inBounds, location⟩ := entry.excludedInTable
    rw [location]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right stride (Nat.le_of_lt inBounds)) table) tableUpper
  have loaded : TableAt body.mem (body.readReg64 .x0) table entries := by
    simpa only [show body.mem = s.mem from bodyMem,
      show body.readReg64 .x0 = s.readReg64 .x0 from stateReg] using entry.ownsRecords
  obtain ⟨bodyPath, stop, tailMem, tailLive, tailOut, value⟩ :=
    scan_execution base body entries table excluded (by rw [show body.mem = s.mem from bodyMem]; exact entry.code)
      (bodyPc.trans (congrArg (· + 12#64) entry.start)) (bodyLive.trans entry.running) loaded
      (cursor.trans entry.tableHeader) (exclude.trans entry.excludeHeader) (count.trans entry.countHeader)
      tableUpper excludeUpper countUpper
  have sameOut : tail.readReg64 .x2 = s.readReg64 .x2 := tailOut.trans bodyOut
  have sameMem : tail.mem = s.mem := tailMem.trans bodyMem
  have returnPath := return_located base tail stop tailLive (by rw [sameMem]; exact entry.code)
    (by rw [sameMem, sameOut]; exact entry.writeResult) (by rw [sameOut]; exact entry.separateCode)
  obtain ⟨finalMem, finalPc, finalStatus, _⟩ := return_effect tail
  have preservedReturn : tail.readReg64 .lr = s.readReg64 .lr := by
    have first := (abi_roll s setupSites).2 30 (by decide)
    have second := (abi_roll body positions).2 30 (by decide)
    exact second.trans first
  have endValue : tail.readReg64 .x3 =
      BitVec.ofNat 64 (reference (s.mem.read64 (s.readReg64 .x1)) excluded table entries) := by
    change tail.readReg64 .x3 = _ at value
    change body.readReg64 .x5 = _ at peer
    rw [peer, search_reference] at value
    exact value
  refine ⟨(setup.append bodyPath).append ?_, ?_, ?_, ?_, (abi_roll _ _).1, (abi_roll _ _).2⟩
  · rw [roll_append]
    exact returnPath
  · simpa only [callSites, roll_append] using finalPc.trans preservedReturn
  · simpa only [callSites, roll_append] using finalStatus
  · change (roll s (callSites s entries.length)).mem = _
    rw [callSites, roll_append, roll_append]
    exact finalMem.trans (by rw [sameMem, sameOut, endValue])

private theorem segment_size (s : State) : (scanSegment s).sites.length ≤ 16 := by
  unfold scanSegment
  dsimp only
  split <;> try split <;> try split <;> try split
  all_goals simp only [List.length_append, List.length_cons, List.length_nil, Segment.sites]
  all_goals omega

private theorem scan_size (s : State) (remaining : Nat) :
    (scanSites s remaining).length ≤ 16 * (remaining + 1) := by
  induction remaining generalizing s with
  | zero => exact segment_size s
  | succ n ih =>
    rw [scanSites]
    split
    · rw [List.length_append]
      have one := segment_size s
      have rest := ih (roll s (scanSegment s).sites)
      omega
    · have one := segment_size s
      omega

theorem call_size (s : State) (count : Nat) : (callSites s count).length ≤ 16 * count + 22 := by
  simp only [callSites, List.length_append, setupSites, returnSites, List.length_cons, List.length_nil]
  have scan := scan_size (roll s [0, 1, 2]) count
  omega

theorem call_frame {base : Word} {s : State} {extent table excluded : Nat} {entries : List Entry}
    (entry : CallBoundary base s extent table excluded entries) (address : Word)
    (out : ∀ i : Fin 8, address ≠ s.readReg64 .x2 + BitVec.ofNat 64 i.val) :
    (roll s (callSites s entries.length)).mem.cells address = s.mem.cells address := by
  rw [(call_execution entry).2.2.2.1]
  exact write64_outside _ _ _ _ out

inductive Access where
  | read (address : Word) (width : Nat)
  | write (address : Word) (width : Nat)
  deriving DecidableEq

def accesses (s : State) : Instr → List Access
  | .ldr _ width _ _ mode => [.read (evalAddrMode s mode).1 width.bytes]
  | .ldp .W64 false _ _ mode =>
    let address := (evalAddrMode s mode).1
    [.read address 8, .read (address + 8) 8]
  | .str width _ mode => [.write (evalAddrMode s mode).1 width.bytes]
  | _ => []

abbrev Observation := Word × List Access

def observePath (s : State) : List Nat → List Observation
  | [] => []
  | i :: rest => (s.pc, accesses s instructions[i]!) :: observePath (stepEffect s i) rest

inductive ObservedStep (base : Word) : State → Observation → State → Prop
  | retire {s : State} (site : Fin 21)
      (running : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[site.val])
      (grant : permitted s instructions[site.val]) :
      ObservedStep base s (s.pc, accesses s instructions[site.val])
        ((program base).evalInst instructions[site.val] s)

inductive ObservedRun (base : Word) : State → List Observation → State → Prop
  | done (s : State) : ObservedRun base s [] s
  | next {s u t : State} {event : Observation} {rest : List Observation}
      (current : ObservedStep base s event u)
      (following : ObservedRun base u rest t) :
      ObservedRun base s (event :: rest) t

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

theorem observed_call {base : Word} {s : State} {extent table excluded : Nat} {entries : List Entry}
    (entry : CallBoundary base s extent table excluded entries) :
    ObservedRun base s (observePath s (callSites s entries.length))
      (roll s (callSites s entries.length)) :=
  (call_execution entry).1.observed

end Libp2p.PeerOther.ARM64
