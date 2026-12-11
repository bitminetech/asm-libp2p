import Proofs.PeerOtherARM64Schedule

namespace Libp2p.PeerOther.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient read64_after_write64)

private theorem observe_append (s : State) (a b : List Nat) :
    observePath s (a ++ b) = observePath s a ++ observePath (roll s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.cons_append, observePath, roll, ih]

theorem referenceTrace_readCount (base state key : Word) (exclude cursor : Nat) (entries : List Entry) :
    (referenceTrace base state key exclude cursor entries).length ≤ 16 * (entries.length + 1) := by
  induction entries generalizing cursor with
  | nil => simp [referenceTrace]
  | cons entry rest ih =>
    have seg : (segmentSites key exclude cursor entry).length ≤ 16 := by
      unfold segmentSites
      split <;> try split <;> try split
      all_goals simp only [List.length_cons, List.length_nil]
      all_goals omega
    simp only [referenceTrace]
    split
    · simp only [List.length_map, List.length_cons]
      omega
    · simp only [List.length_append, List.length_map, List.length_cons]
      have tail := ih (cursor + stride)
      omega

set_option linter.unusedSimpArgs false in
private theorem locate_scan_events {base : Word} {s : State}
    (pc : s.pc = base + 12#64) :
    observePath s (scanSegment s).sites =
      (scanSegment s).sites.map (scanEvent base (s.readReg64 .x0) (s.readReg64 .x3)) := by
  simp only [scanSegment, view, record]
  split <;> try split <;> try split <;> try split
  all_goals dsimp only
  all_goals simp only [Reg.x0, Reg.x3, Reg.x4, Reg.x5, Reg.x6, BitVec.add_assoc] at *
  all_goals
    simp [observePath, scanEvent, accesses, stepEffect, ARM64.write, ARM64.load, instructions,
      evalAddrMode, pc, Reg.x0, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8,
      BitVec.add_assoc, ShellSize.ARM64.compare_zero,
      ShellAddress.ARM64.compare32_zero, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), *]

set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
theorem scan_observations (base : Word) (s : State) (entries : List Entry) (cursor exclude : Nat)
    (pc : s.pc = base + 12#64) (inputs : TableAt s.mem (s.readReg64 .x0) cursor entries)
    (cursorReg : s.readReg64 .x3 = BitVec.ofNat 64 cursor)
    (excludeReg : s.readReg64 .x6 = BitVec.ofNat 64 exclude)
    (countReg : s.readReg64 .x4 = BitVec.ofNat 64 entries.length)
    (fit : cursor + entries.length * stride < 2^64)
    (excludeFits : exclude < 2^64) (countFits : entries.length < 2^64) :
    observePath s (scanSites s entries.length) =
      referenceTrace base (s.readReg64 .x0) (s.readReg64 .x5) exclude cursor entries := by
  induction entries generalizing s cursor with
  | nil =>
    have zero : s.readReg64 .x4 = 0#64 := countReg
    have given := locate_scan_events pc
    simp only [scanSites, referenceTrace, List.length_nil]
    simpa only [scanSegment, view, zero, if_pos, List.map_cons, List.map_nil, cursorReg] using given
  | cons entry entries ih =>
    let part := scanSegment s
    let after := roll s part.sites
    have observed := locate_scan_events pc
    obtain ⟨first, phaseGrant, peerGrant, rest⟩ := inputs
    have recordValue : record s = entry := by
      simpa [record, view, cursorReg, loadedEntry] using first
    have nonzero : s.readReg64 .x4 ≠ 0#64 := by
      intro h
      have z := congrArg BitVec.toNat (countReg.symm.trans h)
      have bounded : entries.length + 1 < 2^64 := countFits
      simp only [List.length_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded] at z
      omega
    have offsetFits : cursor < 2^64 := by omega
    have compare : (s.readReg64 .x3 = s.readReg64 .x6) ↔ cursor = exclude := by
      rw [cursorReg, excludeReg]
      constructor
      · intro h
        have values := congrArg BitVec.toNat h
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFits, Nat.mod_eq_of_lt excludeFits] using values
      · intro h
        rw [h]
    have ⟨nextPc, memory, _, stateReg, _, nextCursor, nextCount, peerReg, nextExclude⟩ := segment_effect s
    have restFits : cursor + stride + entries.length * stride < 2^64 := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at fit
      omega
    have partSites : part.sites = segmentSites (s.readReg64 .x5) exclude cursor entry := by
      simp only [part, scanSegment, view, segmentSites, if_neg nonzero, compare, recordValue]
      split <;> try split <;> try split
      all_goals rfl
    have reuse (again : part.resume = true) (delta : part.pcDelta = 0#64)
        (shift : part.cursor = s.readReg64 .x3 + 1680)
        (decrement : part.count = s.readReg64 .x4 - 1) :
        observePath s (scanSites s (entry :: entries).length) =
          (part.sites.map (scanEvent base (s.readReg64 .x0) (s.readReg64 .x3))) ++
          referenceTrace base (s.readReg64 .x0) (s.readReg64 .x5) exclude (cursor + stride) entries := by
      have expand : scanSites s (entry :: entries).length =
          part.sites ++ scanSites after entries.length := by
        change (if part.resume then part.sites ++ scanSites after entries.length else part.sites) = _
        rw [if_pos again]
      rw [expand, observe_append, observed]
      have newPc : after.pc = base + 12#64 := by rw [nextPc, delta, BitVec.add_zero, pc]
      have newTable : TableAt after.mem (after.readReg64 .x0) (cursor + stride) entries := by
        rw [memory, stateReg]
        exact rest
      have newCursor : after.readReg64 .x3 = BitVec.ofNat 64 (cursor + stride) := by
        rw [nextCursor, shift, cursorReg, BitVec.ofNat_add]
        rfl
      have newCount : after.readReg64 .x4 = BitVec.ofNat 64 entries.length := by
        rw [nextCount, decrement, countReg, List.length_cons, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      have later := ih after (cursor + stride) newPc newTable newCursor (nextExclude.trans excludeReg)
        newCount restFits (by simp only [List.length_cons] at countFits; omega)
      change after.readReg64 .x5 = _ at peerReg
      rw [stateReg, peerReg] at later
      rw [later]
    by_cases skip : cursor = exclude
    · have h := compare.mpr skip
      have out := reuse (by simp [part, scanSegment, view, nonzero, h])
        (by simp [part, scanSegment, view, nonzero, h])
        (by simp [part, scanSegment, view, nonzero, h])
        (by simp [part, scanSegment, view, nonzero, h])
      rw [partSites, cursorReg] at out
      simpa only [referenceTrace, qualifies, skip, ne_eq, not_true_eq_false, false_and,
        decide_false, Bool.false_eq_true, if_false] using out
    · have h : s.readReg64 .x3 ≠ s.readReg64 .x6 := fun e => skip (compare.mp e)
      by_cases phase : entry.phase = 6#32
      · by_cases key : entry.peer = s.readReg64 .x5
        · have stop : part.resume = false := by simp [part, scanSegment, view, nonzero, h, recordValue, phase, key]
          have expand : scanSites s (entry :: entries).length = part.sites := by
            change (if part.resume then part.sites ++ scanSites after entries.length else part.sites) = _
            rw [if_neg (by simp [stop])]
          rw [expand, observed, partSites, cursorReg]
          simp only [referenceTrace, qualifies, skip, phase, key, ne_eq, not_false_eq_true,
            and_self, decide_true, if_true]
        · have out := reuse (by simp [part, scanSegment, view, nonzero, h, recordValue, phase, key])
            (by simp [part, scanSegment, view, nonzero, h, recordValue, phase, key])
            (by simp [part, scanSegment, view, nonzero, h, recordValue, phase, key])
            (by simp [part, scanSegment, view, nonzero, h, recordValue, phase, key])
          rw [partSites, cursorReg] at out
          simpa [referenceTrace, qualifies, skip, phase, key] using out
      · have out := reuse (by simp [part, scanSegment, view, nonzero, h, recordValue, phase])
          (by simp [part, scanSegment, view, nonzero, h, recordValue, phase])
          (by simp [part, scanSegment, view, nonzero, h, recordValue, phase])
          (by simp [part, scanSegment, view, nonzero, h, recordValue, phase])
        rw [partSites, cursorReg] at out
        simpa [referenceTrace, qualifies, skip, phase] using out

private theorem setup_observed (base : Word) (s : State) (pc : s.pc = base) :
    observePath s setupSites = setupObservations base (s.readReg64 .x0) (s.readReg64 .x1) := by
  simp [observePath, setupSites, setupObservations, accesses, stepEffect, ARM64.load, ARM64.write,
    instructions, evalAddrMode, Reg.x0, Reg.x1, Reg.x3, Reg.x4, Reg.x5, Reg.x6, BitVec.add_assoc, pc]

private theorem return_observed (base : Word) (s : State) (pc : s.pc = base + 72#64) :
    observePath s returnSites = returnObservations base (s.readReg64 .x2) := by
  simp [observePath, returnSites, returnObservations, accesses, stepEffect, ARM64.write,
    instructions, evalAddrMode, pc, BitVec.add_assoc]

theorem public_observations {base : Word} {s : State} {extent table exclude : Nat} {entries : List Entry}
    (entry : CallBoundary base s extent table exclude entries) :
    observePath s (callSites s entries.length) =
      publicObservations base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
        (s.mem.read64 (s.readReg64 .x1)) exclude table entries := by
  let body := roll s setupSites
  let positions := scanSites body entries.length
  have ⟨bodyPc, bodyMem, bodyLive, stateReg, bodyOut, cursor, count, peer, excluded⟩ := setup_effect s
  have fit : table + entries.length * stride < 2^64 := by
    have tableFits := entry.layout.tableFits
    have endFits := entry.layout.endFits
    omega
  have excludeFits : exclude < 2^64 := by
    obtain ⟨i, inBounds, location⟩ := entry.excludedInTable
    rw [location]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right stride (Nat.le_of_lt inBounds)) table) fit
  have countFits : entries.length < 2^64 := by
    have c := entry.layout.countFits
    unfold maxConnectionSlots at c
    omega
  have located : TableAt body.mem (body.readReg64 .x0) table entries := by
    rw [bodyMem, stateReg]
    exact entry.ownsRecords
  have pc : body.pc = base + 12#64 := by rw [bodyPc, entry.start]
  have loopEvents :=
    scan_observations base body entries table exclude pc located (cursor.trans entry.tableHeader)
      (excluded.trans entry.excludeHeader) (count.trans entry.countHeader) fit excludeFits countFits
  have ⟨_, endPC, _, _, out, _⟩ :=
    scan_execution base body entries table exclude (by rw [show body.mem = s.mem from bodyMem]; exact entry.code)
      pc (bodyLive.trans entry.running) located (cursor.trans entry.tableHeader)
      (excluded.trans entry.excludeHeader) (count.trans entry.countHeader) fit excludeFits countFits
  have finish := return_observed base (roll body positions) endPC
  rw [out, bodyOut] at finish
  change body.readReg64 .x0 = _ at stateReg
  change body.readReg64 .x5 = _ at peer
  rw [stateReg, peer] at loopEvents
  rw [callSites, observe_append, observe_append, roll_append, setup_observed base s entry.start]
  rw [loopEvents, finish]
  rfl

end Libp2p.PeerOther.ARM64
