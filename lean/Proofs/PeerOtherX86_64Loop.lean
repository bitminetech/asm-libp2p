import Proofs.PeerOther
import Proofs.PeerOtherX86_64Segments

namespace Libp2p.PeerOther.X86_64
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

def scanSites (s : Cpu) : Nat → List Nat
  | 0 => (scanSegment s).sites
  | remaining + 1 =>
    let part := scanSegment s
    if part.resume then part.sites ++ scanSites (roll s part.sites) remaining else part.sites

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
theorem scan_execution (rights : Rights) (base : Val) (s : Cpu) (entries : List Entry) (cursor excluded : Nat)
    (branches : Branches base) (execute : CodeRights rights base)
    (code : ImageLoaded base s.mem) (pc : s.rip = base + 21#64) (running : s.ms = none)
    (inputs : TableAt rights s.mem (s.regs.rdi) cursor entries)
    (cursorReg : s.regs.rax = BitVec.ofNat 64 cursor)
    (excludedReg : s.regs.r9 = BitVec.ofNat 64 excluded)
    (countReg : s.regs.rcx = BitVec.ofNat 64 entries.length)
    (bounded : cursor + entries.length * stride < 2^64)
    (excludedFits : excluded < 2^64) (countFits : entries.length < 2^64) :
    let path := scanSites s entries.length
    let t := roll s path
    Located rights base s path ∧ t.rip = base + 60#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs.rdx = s.regs.rdx ∧
    t.regs.rax = BitVec.ofNat 64 (search (s.regs.r8) excluded cursor entries).1 ∧
    eventPath s path = scanTrace base s.regs.rdi s.regs.r8 excluded cursor entries := by
  induction entries generalizing s cursor with
  | nil =>
    have zero : s.regs.rcx = 0#64 := countReg
    have noRecord : (scanSegment s).sites = [4,5,16] := by simp [scanSegment, zero]
    have loc : Located rights base s (scanSegment s).sites := segment_located rights base s pc
      branches running code execute (fun h => False.elim (h zero)) (fun h => False.elim (h zero))
    have effect := segment_effect base s pc branches
    simp [scanSegment, zero] at effect
    dsimp only [List.length_nil, scanSites, search]
    rw [← noRecord] at effect
    refine ⟨loc, ?_, effect.2.1, effect.2.2.1.trans running, effect.2.2.2.2.1, effect.2.2.2.2.2.1, ?_⟩
    · rw [effect.1, pc, BitVec.add_assoc]
      rfl
    · rw [segment_events base s pc branches, noRecord, cursorReg]
      rfl
  | cons entry entries ih =>
    let part := scanSegment s
    let after := roll s part.sites
    obtain ⟨first, readPhase, readPeer, tail⟩ := inputs
    have decoded : record s = entry := by
      simpa [record, cursorReg] using first
    have countPos : s.regs.rcx ≠ 0#64 := by
      rw [countReg]
      exact countNonzero countFits
    have located : Located rights base s part.sites :=
      segment_located rights base s pc branches running code execute
        (fun _ => by simpa [cursorReg] using readPhase)
        (fun _ => by simpa [cursorReg] using readPeer)
    have ⟨atPC, memory, live, stateReg, outReg, newCursor, newCount, peerReg, nextExclusion⟩ :=
      segment_effect base s pc branches
    have cursorFit : cursor < 2^64 := by omega
    have excludedHere : (s.regs.rax = s.regs.r9) ↔ cursor = excluded := by
      rw [cursorReg, excludedReg, cursor_eq cursorFit excludedFits]
    have restFit : cursor + stride + entries.length * stride < 2^64 := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at bounded
      omega
    have nextCountFit : entries.length < 2^64 := by simp only [List.length_cons] at countFits; omega
    have recur (again : part.resume = true) (delta : part.delta = 0#64)
        (cursorValue : part.cursor = s.regs.rax + 1680)
        (countValue : part.count = s.regs.rcx - 1) :
        let path := scanSites s (entry :: entries).length
        let t := roll s path
        Located rights base s path ∧ t.rip = base + 60#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
        t.regs.rdx = s.regs.rdx ∧
        t.regs.rax =
          BitVec.ofNat 64 (search (s.regs.r8) excluded (cursor + stride) entries).1 ∧
        eventPath s path = part.sites.map (middleEvent base s.regs.rdi (BitVec.ofNat 64 cursor)) ++
          scanTrace base s.regs.rdi s.regs.r8 excluded (cursor + stride) entries := by
      have newAt : after.rip = base + 21#64 := by rw [atPC, delta, BitVec.add_zero, pc]
      have readAgain : TableAt rights after.mem (after.regs.rdi) (cursor + stride) entries := by
        rw [memory, stateReg]
        exact tail
      have nextCursor : after.regs.rax = BitVec.ofNat 64 (cursor + stride) := by
        rw [newCursor, cursorValue, cursorReg, cursorAdvance]
      have nextCount : after.regs.rcx = BitVec.ofNat 64 entries.length := by
        rw [newCount, countValue, countReg, List.length_cons, countDecreases]
      have nextExc : after.regs.r9 = BitVec.ofNat 64 excluded := nextExclusion.trans excludedReg
      obtain ⟨nextLocation, endPC, endMem, endLive, endOut, endValue, endEvents⟩ :=
        ih after (cursor + stride) (by rwa [memory]) newAt (live.trans running) readAgain
          nextCursor nextExc nextCount restFit nextCountFit
      have expandPath : scanSites s (entry :: entries).length =
          part.sites ++ scanSites after entries.length := by
        change (if part.resume then part.sites ++ scanSites after entries.length else part.sites) = _
        rw [if_pos again]
      dsimp only
      rw [expandPath, roll_append, eventPath_append]
      refine ⟨located.append nextLocation, endPC, endMem.trans memory, endLive, endOut.trans outReg, ?_, ?_⟩
      · change after.regs.r8 = _ at peerReg
        rw [peerReg] at endValue
        exact endValue
      · change eventPath s part.sites ++ eventPath after (scanSites after entries.length) = _
        change after.regs.rdi = _ at stateReg
        change after.regs.r8 = _ at peerReg
        rw [endEvents, stateReg, peerReg]
        change eventPath s (scanSegment s).sites ++ _ = _
        rw [segment_events base s pc branches, cursorReg]
    by_cases skip : cursor = excluded
    · have eq := excludedHere.mpr skip
      have loop := recur (by simp [part, scanSegment, countPos, eq])
        (by simp [part, scanSegment, countPos, eq])
        (by simp [part, scanSegment, countPos, eq])
        (by simp [part, scanSegment, countPos, eq])
      simpa only [search, scanTrace, if_pos skip, part, scanSegment, if_neg countPos, if_pos eq] using loop
    · have ne : s.regs.rax ≠ s.regs.r9 := fun h => skip (excludedHere.mp h)
      by_cases phase : entry.phase = 6#32
      · by_cases same : entry.peer = s.regs.r8
        · have stop : part.resume = false := by
            simp [part, scanSegment, countPos, ne, decoded, phase, same]
          have delta : part.delta = 39#64 := by
            simp [part, scanSegment, countPos, ne, decoded, phase, same]
          have chosen : part.cursor = s.regs.rax := by
            simp [part, scanSegment, countPos, ne, decoded, phase, same]
          have endPC : after.rip = base + 60#64 := by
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
              if_neg (not_not_intro same)] using endValue,
            by
              rw [segment_events base s pc branches, cursorReg]
              simp [part, scanSegment, scanTrace, skip, countPos, ne, decoded, phase, same]⟩
        · have loop := recur (by simp [part, scanSegment, countPos, ne, decoded, phase, same])
            (by simp [part, scanSegment, countPos, ne, decoded, phase, same])
            (by simp [part, scanSegment, countPos, ne, decoded, phase, same])
            (by simp [part, scanSegment, countPos, ne, decoded, phase, same])
          simpa only [search, scanTrace, if_neg skip, if_neg (not_not_intro phase), if_pos same,
            part, scanSegment, if_neg countPos, if_neg ne, decoded] using loop
      · have loop := recur (by simp [part, scanSegment, countPos, ne, decoded, phase])
          (by simp [part, scanSegment, countPos, ne, decoded, phase])
          (by simp [part, scanSegment, countPos, ne, decoded, phase])
          (by simp [part, scanSegment, countPos, ne, decoded, phase])
        simpa only [search, scanTrace, if_neg skip, if_pos phase, part, scanSegment,
          if_neg countPos, if_neg ne, decoded] using loop

end Libp2p.PeerOther.X86_64
