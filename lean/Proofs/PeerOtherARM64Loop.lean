import Proofs.PeerOther
import Proofs.PeerOtherARM64Segments

namespace Libp2p.PeerOther.ARM64
open Arm64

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

def scanSites (s : State) : Nat → List Nat
  | 0 => (scanSegment s).sites
  | remaining + 1 =>
    let part := scanSegment s
    if part.resume then part.sites ++ scanSites (roll s part.sites) remaining else part.sites

def loadedEntry (memory : Memory) (state : Word) (offset : Nat) : Entry :=
  let p := state + BitVec.ofNat 64 offset
  ⟨memory.read32 (p + 4#64), memory.read64 (p + 16#64)⟩

def TableAt (memory : Memory) (state : Word) (cursor : Nat) : List Entry → Prop
  | [] => True
  | entry :: rest =>
    let p := state + BitVec.ofNat 64 cursor
    loadedEntry memory state cursor = entry ∧
    memory.canRead (p + 4#64) 4 = true ∧
    memory.canRead (p + 16#64) 8 = true ∧
    TableAt memory state (cursor + stride) rest

private theorem cursorAdvance (cursor : Nat) :
    BitVec.ofNat 64 cursor + 1680 = BitVec.ofNat 64 (cursor + stride) := by
  rw [BitVec.ofNat_add]
  rfl

private theorem countDecreases (count : Nat) :
    BitVec.ofNat 64 (count + 1) - 1 = BitVec.ofNat 64 count := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem cursor_eq {cursor excluded : Nat}
    (fit : cursor < 2^64) (excludedFit : excluded < 2^64) :
    (BitVec.ofNat 64 cursor = BitVec.ofNat 64 excluded) ↔ cursor = excluded := by
  constructor
  · intro same
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt excludedFit]
      using congrArg BitVec.toNat same
  · rintro rfl
    rfl

private theorem countNonzero {count : Nat} (bound : count + 1 < 2^64) :
    BitVec.ofNat 64 (count + 1) ≠ 0#64 := by
  intro equal
  have seen := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at seen
  omega

set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
theorem scan_execution (base : Word) (s : State) (entries : List Entry) (cursor excluded : Nat)
    (code : HasImage base s.mem) (pc : s.pc = base + 12#64) (running : s.status = .Running)
    (inputs : TableAt s.mem (s.readReg64 .x0) cursor entries)
    (cursorReg : s.readReg64 .x3 = BitVec.ofNat 64 cursor)
    (excludedReg : s.readReg64 .x6 = BitVec.ofNat 64 excluded)
    (countReg : s.readReg64 .x4 = BitVec.ofNat 64 entries.length)
    (bounded : cursor + entries.length * stride < 2^64)
    (excludedFits : excluded < 2^64) (countFits : entries.length < 2^64) :
    let path := scanSites s entries.length
    let t := roll s path
    Located base s path ∧ t.pc = base + 72#64 ∧ t.mem = s.mem ∧ t.status = .Running ∧
    t.readReg64 .x2 = s.readReg64 .x2 ∧
    t.readReg64 .x3 = BitVec.ofNat 64 (search (s.readReg64 .x5) excluded cursor entries).1 := by
  induction entries generalizing s cursor with
  | nil =>
    have zero : s.readReg64 .x4 = 0#64 := countReg
    have noRecord : (scanSegment s).sites = [3, 17] := by simp [scanSegment, view, zero]
    have loc : Located base s [3,17] := by
      simp [Located, stepEffect, write, instructions, permitted, Reg.x3, zero, pc, running, code, BitVec.add_assoc]
    dsimp only [List.length_nil, scanSites, search]
    rw [noRecord]
    exact ⟨loc, by simp [roll, stepEffect, write, Reg.x2, Reg.x3, zero, pc, running, BitVec.add_assoc]⟩
  | cons entry entries ih =>
    let part := scanSegment s
    let after := roll s part.sites
    obtain ⟨first, readPhase, readPeer, tail⟩ := inputs
    have decoded : record s = entry := by
      simpa [record, view, cursorReg, loadedEntry] using first
    have countPos : s.readReg64 .x4 ≠ 0#64 := by
      rw [countReg]
      exact countNonzero countFits
    have located : Located base s part.sites :=
      segment_located base s pc running code (by simpa [cursorReg] using readPhase)
        (by simpa [cursorReg] using readPeer)
    have ⟨atPC, memory, live, stateReg, outReg, newCursor, newCount, peerReg, nextExclusion⟩ :=
      segment_effect s
    have cursorFit : cursor < 2^64 := by omega
    have excludedHere : (s.readReg64 .x3 = s.readReg64 .x6) ↔ cursor = excluded := by
      rw [cursorReg, excludedReg, cursor_eq cursorFit excludedFits]
    have restFit : cursor + stride + entries.length * stride < 2^64 := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at bounded
      omega
    have nextCountFit : entries.length < 2^64 := by simp only [List.length_cons] at countFits; omega
    have recur (again : part.resume = true) (delta : part.pcDelta = 0#64)
        (cursorValue : part.cursor = s.readReg64 .x3 + 1680)
        (countValue : part.count = s.readReg64 .x4 - 1) :
        let path := scanSites s (entry :: entries).length
        let t := roll s path
        Located base s path ∧ t.pc = base + 72#64 ∧ t.mem = s.mem ∧ t.status = .Running ∧
        t.readReg64 .x2 = s.readReg64 .x2 ∧
        t.readReg64 .x3 =
          BitVec.ofNat 64 (search (s.readReg64 .x5) excluded (cursor + stride) entries).1 := by
      have newAt : after.pc = base + 12#64 := by rw [atPC, delta, BitVec.add_zero, pc]
      have readAgain : TableAt after.mem (after.readReg64 .x0) (cursor + stride) entries := by
        rw [memory, stateReg]
        exact tail
      have nextCursor : after.readReg64 .x3 = BitVec.ofNat 64 (cursor + stride) := by
        rw [newCursor, cursorValue, cursorReg, cursorAdvance]
      have nextCount : after.readReg64 .x4 = BitVec.ofNat 64 entries.length := by
        rw [newCount, countValue, countReg, List.length_cons, countDecreases]
      have nextExc : after.readReg64 .x6 = BitVec.ofNat 64 excluded := nextExclusion.trans excludedReg
      obtain ⟨nextLocation, endPC, endMem, endLive, endOut, endValue⟩ :=
        ih after (cursor + stride) (by rwa [memory]) newAt (live.trans running) readAgain
          nextCursor nextExc nextCount restFit nextCountFit
      have expandPath : scanSites s (entry :: entries).length =
          part.sites ++ scanSites after entries.length := by
        change (if part.resume then part.sites ++ scanSites after entries.length else part.sites) = _
        rw [if_pos again]
      dsimp only
      rw [expandPath, roll_append]
      exact ⟨located.append nextLocation, endPC, endMem.trans memory, endLive, endOut.trans outReg,
        by
          change after.readReg64 .x5 = _ at peerReg
          rw [peerReg] at endValue
          exact endValue⟩
    by_cases skip : cursor = excluded
    · have eq := excludedHere.mpr skip
      have loop := recur (by simp [part, scanSegment, view, countPos, eq])
        (by simp [part, scanSegment, view, countPos, eq])
        (by simp [part, scanSegment, view, countPos, eq])
        (by simp [part, scanSegment, view, countPos, eq])
      simpa only [search, if_pos skip] using loop
    · have ne : s.readReg64 .x3 ≠ s.readReg64 .x6 := fun h => skip (excludedHere.mp h)
      by_cases phase : entry.phase = 6#32
      · by_cases same : entry.peer = s.readReg64 .x5
        · have stop : part.resume = false := by
            simp [part, scanSegment, view, countPos, ne, decoded, phase, same]
          have delta : part.pcDelta = 60#64 := by
            simp [part, scanSegment, view, countPos, ne, decoded, phase, same]
          have chosen : part.cursor = s.readReg64 .x3 := by
            simp [part, scanSegment, view, countPos, ne, decoded, phase, same]
          have endPC : after.pc = base + 72#64 := by
            rw [atPC, delta, pc, BitVec.add_assoc]
            rfl
          have endValue := newCursor.trans (chosen.trans cursorReg)
          have reduced : scanSites s (entry :: entries).length = part.sites := by
            change (if part.resume then part.sites ++ scanSites after entries.length else part.sites) = _
            rw [if_neg (by simp [stop])]
          dsimp only
          rw [reduced]
          exact ⟨located, endPC, memory, live.trans running, outReg,
            by simpa only [search, if_neg skip, if_neg (not_not_intro phase),
              if_neg (not_not_intro same)] using endValue⟩
        · have loop := recur (by simp [part, scanSegment, view, countPos, ne, decoded, phase, same])
            (by simp [part, scanSegment, view, countPos, ne, decoded, phase, same])
            (by simp [part, scanSegment, view, countPos, ne, decoded, phase, same])
            (by simp [part, scanSegment, view, countPos, ne, decoded, phase, same])
          simpa only [search, if_neg skip, if_neg (not_not_intro phase), if_pos same] using loop
      · have loop := recur (by simp [part, scanSegment, view, countPos, ne, decoded, phase])
          (by simp [part, scanSegment, view, countPos, ne, decoded, phase])
          (by simp [part, scanSegment, view, countPos, ne, decoded, phase])
          (by simp [part, scanSegment, view, countPos, ne, decoded, phase])
        simpa only [search, if_neg skip, if_pos phase] using loop

end Libp2p.PeerOther.ARM64
