import Proofs.IpCountARM64
import Proofs.IpCountARM64Schedule

namespace Libp2p.IpCount.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient read64_after_write64)

private theorem observe_append (s : State) (a b : List Nat) :
    observePath s (a ++ b) = observePath s a ++ observePath (roll s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.cons_append, observePath, roll, ih]

set_option linter.unusedSimpArgs false in
private theorem locate_scan_events {base : Word} {s : State}
    (pc : s.pc = base + 24#64) :
    observePath s (scanSegment s).sites =
      (scanSegment s).sites.map (scanEvent base (s.readReg64 .x0) (s.readReg64 .x3)) := by
  simp only [scanSegment, view, record, loopKey, segmentSites]
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split)
  all_goals dsimp only
  all_goals simp only [Reg.x0, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x9, Reg.x10, BitVec.add_assoc] at *
  all_goals
    simp [observePath, scanEvent, accesses, stepEffect, ARM64.write, ARM64.load, instructions,
      evalAddrMode, pc, Reg.x0, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.x10,
      BitVec.add_assoc, ShellSize.ARM64.compare_zero,
      ShellAddress.ARM64.compare32_zero, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), *]

set_option linter.unusedSimpArgs false in
theorem scan_observations (base : Word) (s : State) (entries : List Entry) (cursor : Nat)
    (pc : s.pc = base + 24#64) (inputs : TableAt s.mem (s.readReg64 .x0) cursor entries)
    (cursorReg : s.readReg64 .x3 = BitVec.ofNat 64 cursor)
    (countReg : s.readReg64 .x4 = BitVec.ofNat 64 entries.length)
    (countFits : entries.length < 2^64) :
    observePath s (scanSites (loopKey s) entries) =
      referenceTrace base (s.readReg64 .x0) (loopKey s) cursor entries := by
  induction entries generalizing s cursor with
  | nil =>
    have zero : s.readReg64 .x4 = 0#64 := countReg
    simp [scanSites, referenceTrace, observePath, instructions, accesses, scanEvent, pc]
  | cons entry entries ih =>
    let part := scanSegment s
    let after := roll s part.sites
    have observed := locate_scan_events pc
    obtain ⟨first, _, _, _, _, rest⟩ := inputs
    have recordValue : record s = entry := by
      simpa [record, view, cursorReg, loadedEntry] using first
    have nonzero : s.readReg64 .x4 ≠ 0#64 := by
      intro h
      have z := congrArg BitVec.toNat (countReg.symm.trans h)
      have bounded : entries.length + 1 < 2^64 := countFits
      simp only [List.length_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded] at z
      omega
    have description : part = ⟨segmentSites (loopKey s) entry, true, 0,
        s.readReg64 .x3 + 184, s.readReg64 .x4 - 1,
        s.readReg64 .x6 + (if qualifies (loopKey s) entry then 1 else 0)⟩ := by
      simp [part, scanSegment, view, nonzero, recordValue]
    have ⟨nextPc, memory, _, stateReg, _, nextCursor, nextCount, peerReg, _⟩ := segment_effect s
    change after.pc = s.pc + part.pcDelta at nextPc
    change after.readReg64 .x3 = part.cursor at nextCursor
    change after.readReg64 .x4 = part.count at nextCount
    change loopKey after = _ at peerReg
    rw [description] at nextPc nextCursor nextCount
    have partSites : part.sites = segmentSites (loopKey s) entry := congrArg Segment.sites description
    have newPc : after.pc = base + 24#64 := by simpa [pc] using nextPc
    have newTable : TableAt after.mem (after.readReg64 .x0) (cursor + stride) entries := by
      rw [memory, stateReg]
      exact rest
    have newCursor : after.readReg64 .x3 = BitVec.ofNat 64 (cursor + stride) := by
      rw [nextCursor, cursorReg, BitVec.ofNat_add]
      rfl
    have newCount : after.readReg64 .x4 = BitVec.ofNat 64 entries.length := by
      rw [nextCount, countReg, List.length_cons, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have later := ih after (cursor + stride) newPc newTable newCursor newCount
      (by simp only [List.length_cons] at countFits; omega)
    rw [stateReg, peerReg] at later
    change observePath s (segmentSites (loopKey s) entry ++ _) = _
    rw [← partSites, observe_append]
    change observePath s part.sites ++ observePath after _ = _
    rw [observed, later, cursorReg]
    simp only [referenceTrace, ← partSites]
    rfl

private theorem setup_observed (base : Word) (s : State) (pc : s.pc = base) :
    observePath s setupSites = setupObservations base (s.readReg64 .x0) (s.readReg64 .x1) := by
  simp [observePath, setupSites, setupObservations, accesses, stepEffect, ARM64.load, ARM64.write,
    instructions, evalAddrMode, Reg.x0, Reg.x1, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x9, Reg.x10, BitVec.add_assoc, pc]

private theorem return_observed (base : Word) (s : State) (pc : s.pc = base + 96#64) :
    observePath s returnSites = returnObservations base (s.readReg64 .x2) := by
  simp [observePath, returnSites, returnObservations, accesses, stepEffect, ARM64.write,
    instructions, evalAddrMode, pc, BitVec.add_assoc]

theorem public_observations {base : Word} {s : State} {extent table : Nat} {entries : List Entry}
    (entry : CallBoundary base s extent table entries) :
    observePath s (callSites s entries) =
      publicObservations base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
        (readKey s) table entries := by
  let body := roll s setupSites
  let positions := scanSites (readKey s) entries
  have ⟨bodyPc, bodyMem, bodyLive, stateReg, bodyOut, cursor, count, peer, excluded⟩ := setup_effect s
  have countFits : entries.length < 2^64 := by
    have c := entry.layout.countFits
    change entries.length ≤ 65535 at c
    omega
  have located : TableAt body.mem (body.readReg64 .x0) table entries := by
    rw [bodyMem, stateReg]
    exact entry.ownsRecords
  have pc : body.pc = base + 24#64 := by rw [bodyPc, entry.start]
  have loopEvents :=
    scan_observations base body entries table pc located (cursor.trans entry.tableHeader)
      (count.trans entry.countHeader) countFits
  have ⟨_, endPC, _, _, out, _⟩ :=
    scan_execution base body entries table (by rw [show body.mem = s.mem from bodyMem]; exact entry.code)
      pc (bodyLive.trans entry.running) located (cursor.trans entry.tableHeader)
      (count.trans entry.countHeader) countFits
  change loopKey body = _ at peer
  rw [peer] at endPC out
  have finish := return_observed base (roll body positions) endPC
  rw [out, bodyOut] at finish
  change body.readReg64 .x0 = _ at stateReg
  rw [stateReg, peer] at loopEvents
  rw [callSites, observe_append, observe_append, roll_append, setup_observed base s entry.start]
  rw [loopEvents, finish]
  rfl

end Libp2p.IpCount.ARM64
