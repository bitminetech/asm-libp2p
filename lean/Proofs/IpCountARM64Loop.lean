import Proofs.IpCountARM64Segments

namespace Libp2p.IpCount.ARM64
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

def scanSites (key : Key) : List Entry → List Nat
  | [] => [6]
  | entry :: tail => segmentSites key entry ++ scanSites key tail

private theorem countNonzero {count : Nat} (bound : count + 1 < 2^64) :
    BitVec.ofNat 64 (count + 1) ≠ 0#64 := by
  intro equal
  have seen := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at seen
  omega

set_option linter.unusedSimpArgs false in
theorem scan_execution (base : Word) (s : State) (entries : List Entry) (cursor : Nat)
    (code : HasImage base s.mem) (pc : s.pc = base + 24#64) (running : s.status = .Running)
    (inputs : TableAt s.mem (s.readReg64 .x0) cursor entries)
    (cursorReg : s.readReg64 .x3 = BitVec.ofNat 64 cursor)
    (countReg : s.readReg64 .x4 = BitVec.ofNat 64 entries.length)
    (countFits : entries.length < 2^64) :
    let path := scanSites (loopKey s) entries
    let t := roll s path
    Located base s path ∧ t.pc = base + 96#64 ∧ t.mem = s.mem ∧ t.status = .Running ∧
    t.readReg64 .x2 = s.readReg64 .x2 ∧
    t.readReg64 .x6 = s.readReg64 .x6 + BitVec.ofNat 64 (reference (loopKey s) entries) := by
  induction entries generalizing s cursor with
  | nil =>
    have zero : s.readReg64 .x4 = 0#64 := countReg
    simp [scanSites, Located, roll, stepEffect, instructions, permitted, zero, pc,
      running, code, BitVec.add_assoc]
  | cons entry entries ih =>
    let part := scanSegment s
    let after := roll s part.sites
    obtain ⟨first, readPhase, readPeer, readHigh, readFamily, tail⟩ := inputs
    have decoded : record s = entry := by
      simpa [record, view, cursorReg, loadedEntry] using first
    have countPos : s.readReg64 .x4 ≠ 0#64 := by
      rw [countReg]
      exact countNonzero countFits
    have description : part = ⟨segmentSites (loopKey s) entry, true, 0,
        s.readReg64 .x3 + 184, s.readReg64 .x4 - 1,
        s.readReg64 .x6 + (if qualifies (loopKey s) entry then 1 else 0)⟩ := by
      simp [part, scanSegment, view, countPos, decoded]
    have located : Located base s part.sites :=
      segment_located base s pc running code (by simpa [cursorReg] using readPhase)
        (by simpa [cursorReg] using readPeer)
        (by simpa [cursorReg] using readHigh) (by simpa [cursorReg] using readFamily)
    have ⟨atPC, memory, live, stateReg, outReg, newCursor, newCount, peerReg, total⟩ :=
      segment_effect s
    change after.pc = _ at atPC
    change loopKey after = _ at peerReg
    change after.pc = s.pc + part.pcDelta at atPC
    change after.readReg64 .x3 = part.cursor at newCursor
    change after.readReg64 .x4 = part.count at newCount
    change after.readReg64 .x6 = part.total at total
    rw [description] at atPC newCursor newCount total
    have newAt : after.pc = base + 24#64 := by simpa [pc] using atPC
    have readAgain : TableAt after.mem (after.readReg64 .x0) (cursor + stride) entries := by
      rw [memory, stateReg]
      exact tail
    have nextCursor : after.readReg64 .x3 = BitVec.ofNat 64 (cursor + stride) := by
      rw [newCursor, cursorReg, BitVec.ofNat_add]
      rfl
    have nextCount : after.readReg64 .x4 = BitVec.ofNat 64 entries.length := by
      rw [newCount, countReg, List.length_cons, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨nextLocation, endPC, endMem, endLive, endOut, endValue⟩ :=
      ih after (cursor + stride) (by rwa [memory]) newAt (live.trans running) readAgain
        nextCursor nextCount (by simp only [List.length_cons] at countFits; omega)
    rw [peerReg] at nextLocation endPC endMem endLive endOut endValue
    have sites : part.sites = segmentSites (loopKey s) entry := congrArg Segment.sites description
    change Located base s (segmentSites (loopKey s) entry ++ _) ∧ _
    rw [← sites]
    simp only [scanSites, ← sites, roll_append]
    refine ⟨located.append nextLocation, endPC, endMem.trans memory, endLive, endOut.trans outReg, ?_⟩
    rw [endValue, total, reference_cons, BitVec.ofNat_add]
    cases qualifies (loopKey s) entry <;> simp
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm (1#64)]

end Libp2p.IpCount.ARM64
