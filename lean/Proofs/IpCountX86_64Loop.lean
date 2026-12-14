import Proofs.IpCountX86_64Segments

namespace Libp2p.IpCount.X86_64
open X86

theorem roll_append (s : Cpu) (front back : List Nat) :
    roll s (front ++ back) = roll (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i front ih => exact ih _

theorem Located.append {rights : Rights} {base : Val} {s : Cpu} {front back : List Nat}
    (left : Located rights base s front) (right : Located rights base (roll s front) back) :
    Located rights base s (front ++ back) := by
  induction front generalizing s with
  | nil => exact right
  | cons i front ih =>
    obtain ⟨bound, pc, permit, image, live, execute, next⟩ := left
    exact ⟨bound, pc, permit, image, live, execute, ih next right⟩

def scanSites (key : Key) : List Entry → List Nat
  | [] => [6,7]
  | entry :: rows => segmentSites key entry ++ scanSites key rows

private theorem countNonzero {count : Nat} (bound : count + 1 < 2^64) :
    BitVec.ofNat 64 (count + 1) ≠ 0#64 := by
  intro equal
  have seen := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at seen
  omega

set_option linter.unusedSimpArgs false in
theorem scan_execution (rights : Rights) (base : Val) (s : Cpu) (entries : List Entry)
    (cursor : Nat) (branches : Branches base) (code : CodeRights rights base)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + 28#64) (running : s.ms = none)
    (inputs : TableAt rights s.mem s.regs.rdi cursor entries)
    (cursorReg : s.regs.rax = BitVec.ofNat 64 cursor)
    (countReg : s.regs.rcx = BitVec.ofNat 64 entries.length)
    (countFits : entries.length < 2^64) :
    let path := scanSites (loopKey s) entries
    let t := roll s path
    Located rights base s path ∧ t.rip = base + 75#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs.rdx = s.regs.rdx ∧
    t.regs.r9 = s.regs.r9 + BitVec.ofNat 64 (reference (loopKey s) entries) ∧
    eventPath s path = scanTrace base s.regs.rdi (loopKey s) cursor entries := by
  induction entries generalizing s cursor with
  | nil =>
    have zero : s.regs.rcx = 0#64 := countReg
    have desc : scanSegment s = ⟨[6,7], false, 47, s.regs.rax, 0, s.regs.r9⟩ := by
      simp [scanSegment, zero]
    have loc := segment_located rights base s pc branches running image code
      (fun h => False.elim (h zero)) (fun h => False.elim (h zero)) (fun h => False.elim (h zero)) (fun h => False.elim (h zero))
    have observations := segment_events base s pc branches
    have effect := segment_effect base s pc branches
    simp only [desc] at loc observations effect
    obtain ⟨atPC, mem, live, _, out, _, _, _, total⟩ := effect
    refine ⟨loc, ?_, mem, live.trans running, out, ?_, ?_⟩
    · change (roll s [6,7]).rip = _
      rw [atPC, pc, BitVec.add_assoc]
      rfl
    · simpa [scanSites] using total
    · simpa [scanSites, scanTrace, cursorReg] using observations
  | cons entry entries ih =>
    let part := scanSegment s
    let after := roll s part.sites
    obtain ⟨first, readPhase, readPeer, readHigh, readFamily, tail⟩ := inputs
    have decoded : record s = entry := by
      simpa [record, cursorReg] using first
    have countPos : s.regs.rcx ≠ 0#64 := by
      rw [countReg]
      exact countNonzero countFits
    have description : part = ⟨segmentSites (loopKey s) entry, true, 0,
        s.regs.rax + 184, s.regs.rcx - 1,
        s.regs.r9 + (if qualifies (loopKey s) entry then 1 else 0)⟩ := by
      simp [part, scanSegment, countPos, decoded]
    have located : Located rights base s part.sites :=
      segment_located rights base s pc branches running image code
        (fun _ => by simpa [cursorReg] using readPhase)
        (fun _ => by simpa [cursorReg] using readPeer)
        (fun _ => by simpa [cursorReg] using readHigh) (fun _ => by simpa [cursorReg] using readFamily)
    have observed := segment_events base s pc branches
    have ⟨atPC, memory, live, stateReg, outReg, newCursor, newCount, peerReg, total⟩ :=
      segment_effect base s pc branches
    change after.rip = s.rip + part.delta at atPC
    change after.regs.rax = part.cursor at newCursor
    change after.regs.rcx = part.count at newCount
    change after.regs.r9 = part.total at total
    change loopKey after = loopKey s at peerReg
    rw [description] at atPC newCursor newCount total
    have newAt : after.rip = base + 28#64 := by simpa [pc] using atPC
    have readAgain : TableAt rights after.mem after.regs.rdi (cursor + stride) entries := by
      rw [memory, stateReg]
      exact tail
    have nextCursor : after.regs.rax = BitVec.ofNat 64 (cursor + stride) := by
      rw [newCursor, cursorReg, BitVec.ofNat_add]
      rfl
    have nextCount : after.regs.rcx = BitVec.ofNat 64 entries.length := by
      rw [newCount, countReg, List.length_cons, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨nextLocation, endPC, endMem, endLive, endOut, endValue, endEvents⟩ :=
      ih after (cursor + stride) (by rwa [memory]) newAt (live.trans running) readAgain
        nextCursor nextCount (by simp only [List.length_cons] at countFits; omega)
    rw [peerReg] at nextLocation endPC endMem endLive endOut endValue endEvents
    have sites : part.sites = segmentSites (loopKey s) entry := congrArg Segment.sites description
    change Located rights base s (segmentSites (loopKey s) entry ++ _) ∧ _
    rw [← sites]
    simp only [scanSites, ← sites, roll_append]
    refine ⟨located.append nextLocation, endPC, endMem.trans memory, endLive, endOut.trans outReg, ?_, ?_⟩
    · rw [endValue, total, reference_cons, BitVec.ofNat_add]
      cases qualifies (loopKey s) entry <;> simp
      simp only [BitVec.add_assoc]
      rw [BitVec.add_comm (1#64)]
    · rw [eventPath_append]
      change eventPath s part.sites ++ eventPath after _ = _
      rw [observed, endEvents, stateReg, cursorReg]
      simp only [scanTrace, ← sites]
      rfl

end Libp2p.IpCount.X86_64
