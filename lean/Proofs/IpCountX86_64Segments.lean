import Proofs.IpCountX86_64Slice
import Models.IpCountX86_64Contract

namespace Libp2p.IpCount.X86_64
open X86
set_option maxHeartbeats 1400000
open Libp2p.VarintPut.X86_64 (Observation)

def roll (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => roll (stepEffect s i) rest

def eventPath (s : Cpu) : List Nat → List Observation
  | [] => []
  | i :: rest => observationAt s i :: eventPath (stepEffect s i) rest

theorem eventPath_length (s : Cpu) (path : List Nat) :
    (eventPath s path).length = path.length := by
  induction path generalizing s with
  | nil => rfl
  | cons i rest ih => simp [eventPath, ih]

theorem eventPath_append (s : Cpu) (front back : List Nat) :
    eventPath s (front ++ back) = eventPath s front ++ eventPath (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, eventPath, roll, ih]

def loopKey (s : Cpu) : Key := ⟨s.regs.r8,s.regs.r10,s.regs.r11⟩

def record (s : Cpu) : Entry :=
  let address := s.regs.rdi + s.regs.rax
  ⟨(s.mem.readSize .d (address + 4#64)).setWidth 32, ⟨s.mem.readSize .q (address + 96#64), s.mem.readSize .q (address + 104#64), s.mem.readSize .q (address + 112#64)⟩⟩

structure Segment where
  sites : List Nat
  resume : Bool
  delta : Val
  cursor : Val
  count : Val
  total : Val

def scanSegment (s : Cpu) : Segment :=
  if s.regs.rcx = 0#64 then ⟨[6,7], false, 47, s.regs.rax, 0, s.regs.r9⟩
  else
    ⟨segmentSites (loopKey s) (record s), true, 0, s.regs.rax + 184, s.regs.rcx - 1,
      s.regs.r9 + (if qualifies (loopKey s) (record s) then 1 else 0)⟩

def Located (rights : Rights) (base : Val) (s : Cpu) : List Nat → Prop
  | [] => True
  | i :: rest =>
      i < offsets.length ∧ s.rip = base + BitVec.ofNat 64 offsets[i]! ∧ permits rights s i ∧
      ImageLoaded base s.mem ∧ s.ms = none ∧
      (∀ j : Fin instructions[i]!.len, rights.execute (s.rip + BitVec.ofNat 64 j.val) 1) ∧
      Located rights base (stepEffect s i) rest

inductive Retires (rights : Rights) (base : Val) : Cpu → Nat → Cpu → Prop
  | done (s : Cpu) : Retires rights base s 0 s
  | next {s t : Cpu} (i : Fin 23) (n : Nat)
      (running : s.ms = none) (encoded : fetch base s = some instructions[i.val])
      (grant : permits rights s i.val)
      (executable : ∀ j : Fin instructions[i.val].len,
        rights.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (following : Retires rights base (step instructions[i.val] s) n t) :
      Retires rights base s (n + 1) t

theorem Located.retires {rights : Rights} {base : Val} {s : Cpu} {path : List Nat}
    (located : Located rights base s path) : Retires rights base s path.length (roll s path) := by
  induction path generalizing s with
  | nil => exact .done _
  | cons i rest ih =>
    obtain ⟨bound, pc, permit, image, running, executable, next⟩ := located
    have fit : i < instructions.length := bound
    have encoded := fetch_site base s i bound image (by simpa only [getElem!_pos offsets i bound] using pc)
    rw [getElem!_pos instructions i fit] at encoded executable
    exact .next ⟨i, bound⟩ _ running encoded permit executable
      (by rw [instruction_effect ⟨i, bound⟩ s running]; exact ih next)

def rollSliceWith (back : Val) (s : Slice) : List Nat → Slice
  | [] => s
  | i :: rest => rollSliceWith back (opWith back s i) rest

abbrev rollSlice := rollSliceWith backDelta

theorem slice_roll (s : Cpu) (path : List Nat) (covered : ∀ i ∈ path, 6 ≤ i ∧ i ≤ 19) :
    slice (roll s path) = rollSlice (slice s) path := by
  induction path generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change slice (roll s (i :: rest)) = rollSliceWith backDelta (slice s) (i :: rest)
    rw [roll, rollSliceWith, ih (stepEffect s i) (fun j h => covered j (by simp [h]))]
    obtain ⟨lo, hi⟩ := covered i (by simp)
    rw [slice_step s i lo hi]

private theorem backOffset : (75#64 + backDelta) = 28#64 := by
  decide +kernel

private def SegmentEffect (s : Cpu) (part : Segment) : Prop :=
  let t := roll s part.sites
  t.rip = s.rip + part.delta ∧ t.mem = s.mem ∧ t.ms = s.ms ∧
  t.regs.rdi = s.regs.rdi ∧ t.regs.rdx = s.regs.rdx ∧
  t.regs.rax = part.cursor ∧ t.regs.rcx = part.count ∧
  loopKey t = loopKey s ∧ t.regs.r9 = part.total

private def SliceEffect (start after : Slice) (part : Segment) : Prop :=
  after.pc = start.pc + part.delta ∧ after.memory = start.memory ∧ after.status = start.status ∧
  after.state = start.state ∧ after.output = start.output ∧
  after.cursor = part.cursor ∧ after.count = part.count ∧
  after.key = start.key ∧ after.total = part.total

private theorem projected_effect (s : Cpu) (part : Segment)
    (covered : ∀ i ∈ part.sites, 6 ≤ i ∧ i ≤ 19)
    (effect : SliceEffect (slice s) (rollSlice (slice s) part.sites) part) : SegmentEffect s part := by
  rw [← slice_roll s part.sites covered] at effect
  exact effect

set_option linter.unusedSimpArgs false in
private theorem segment_projected (base : Val) (s : Cpu) (pc : s.rip = base + 28#64)
    (can : Branches base) (back : Val) (offset : 75#64 + back = 28#64) :
    SliceEffect (slice s) (rollSliceWith back (slice s) (scanSegment s).sites) (scanSegment s) := by
  have atLoop := can.loop
  have atAdvance := can.advance
  have atFinish := can.finish
  unfold scanSegment segmentSites
  try dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split)
  all_goals try dsimp only
  all_goals simp only [record, loopKey, BitVec.add_assoc] at *
  all_goals try
    have lookupNe8 : s.regs.r8 ≠ s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 96#64)) :=
      Ne.symm (by with_reducible assumption)
  all_goals try
    have lookupEq8 : s.regs.r8 = s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 96#64)) := by
      apply Classical.byContradiction
      intro unequal
      exact (show ¬ (s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 96#64)) ≠ s.regs.r8)
        from by with_reducible assumption) (Ne.symm unequal)
  all_goals try
    have lookupNe10 : s.regs.r10 ≠ s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 104#64)) :=
      Ne.symm (by with_reducible assumption)
  all_goals try
    have lookupEq10 : s.regs.r10 = s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 104#64)) := by
      apply Classical.byContradiction
      intro unequal
      exact (show ¬ (s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 104#64)) ≠ s.regs.r10)
        from by with_reducible assumption) (Ne.symm unequal)
  all_goals try
    have lookupNe11 : s.regs.r11 ≠ s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 112#64)) :=
      Ne.symm (by with_reducible assumption)
  all_goals try
    have lookupEq11 : s.regs.r11 = s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 112#64)) := by
      apply Classical.byContradiction
      intro unequal
      exact (show ¬ (s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 112#64)) ≠ s.regs.r11)
        from by with_reducible assumption) (Ne.symm unequal)
  all_goals simp [qualifies, SliceEffect, rollSliceWith, opWith, slice, BitVec.add_assoc, pc, offset, *]
  all_goals simp [qualifies, *] at *

theorem segment_covered (s : Cpu) : ∀ i ∈ (scanSegment s).sites, 6 ≤ i ∧ i ≤ 19 := by
  unfold scanSegment segmentSites
  try dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split)
  all_goals simp <;> omega

theorem segment_effect (base : Val) (s : Cpu) (pc : s.rip = base + 28#64)
    (can : Branches base) :
    let part := scanSegment s
    let t := roll s part.sites
    t.rip = s.rip + part.delta ∧ t.mem = s.mem ∧ t.ms = s.ms ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rdx = s.regs.rdx ∧
    t.regs.rax = part.cursor ∧ t.regs.rcx = part.count ∧
    loopKey t = loopKey s ∧ t.regs.r9 = part.total :=
  projected_effect s _ (segment_covered s) (segment_projected base s pc can backDelta backOffset)

def sliceEvents (back : Val) (s : Slice) : List Nat → List Observation
  | [] => []
  | i :: rest =>
    let data := if i = 8 then some (s.state + s.cursor + 4#64, 4)
      else if i = 10 then some (s.state + s.cursor + 96#64, 8)
      else if i = 12 then some (s.state + s.cursor + 104#64, 8)
      else if i = 14 then some (s.state + s.cursor + 112#64, 8) else none
    ⟨s.pc, instructions[i]!.len, data, none⟩ :: sliceEvents back (opWith back s i) rest

theorem eventPath_slice (s : Cpu) (path : List Nat) (covered : ∀ i ∈ path, 6 ≤ i ∧ i ≤ 19) :
    eventPath s path = sliceEvents backDelta (slice s) path := by
  induction path generalizing s with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨lo, hi⟩ := covered i (by simp)
    rw [eventPath, sliceEvents, ih (stepEffect s i) (fun j h => covered j (by simp [h])),
      slice_step s i lo hi]
    have sites : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
    rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option linter.unusedSimpArgs false in
private theorem segment_slice_events (base : Val) (s : Cpu) (pc : s.rip = base + 28#64)
    (can : Branches base) (back : Val) :
    sliceEvents back (slice s) (scanSegment s).sites =
      (scanSegment s).sites.map (middleEvent base s.regs.rdi s.regs.rax) := by
  have atLoop := can.loop
  have atAdvance := can.advance
  have atFinish := can.finish
  unfold scanSegment segmentSites
  try dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split)
  all_goals try dsimp only
  all_goals simp only [record, loopKey, BitVec.add_assoc] at *
  all_goals try
    have lookupNe8 : s.regs.r8 ≠ s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 96#64)) :=
      Ne.symm (by with_reducible assumption)
  all_goals try
    have lookupEq8 : s.regs.r8 = s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 96#64)) := by
      apply Classical.byContradiction
      intro unequal
      exact (show ¬ (s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 96#64)) ≠ s.regs.r8)
        from by with_reducible assumption) (Ne.symm unequal)
  all_goals try
    have lookupNe10 : s.regs.r10 ≠ s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 104#64)) :=
      Ne.symm (by with_reducible assumption)
  all_goals try
    have lookupEq10 : s.regs.r10 = s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 104#64)) := by
      apply Classical.byContradiction
      intro unequal
      exact (show ¬ (s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 104#64)) ≠ s.regs.r10)
        from by with_reducible assumption) (Ne.symm unequal)
  all_goals try
    have lookupNe11 : s.regs.r11 ≠ s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 112#64)) :=
      Ne.symm (by with_reducible assumption)
  all_goals try
    have lookupEq11 : s.regs.r11 = s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 112#64)) := by
      apply Classical.byContradiction
      intro unequal
      exact (show ¬ (s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 112#64)) ≠ s.regs.r11)
        from by with_reducible assumption) (Ne.symm unequal)
  all_goals simp [sliceEvents, opWith, slice, offsets, middleEvent, BitVec.add_assoc, pc, *]

theorem segment_events (base : Val) (s : Cpu) (pc : s.rip = base + 28#64)
    (can : Branches base) :
    eventPath s (scanSegment s).sites =
      (scanSegment s).sites.map (middleEvent base s.regs.rdi s.regs.rax) :=
  (eventPath_slice s _ (segment_covered s)).trans (segment_slice_events base s pc can backDelta)

private theorem code_right (rights : Rights) (base : Val) (grant : CodeRights rights base)
    (i : Fin 23) :
    ∀ j : Fin instructions[i.val]!.len,
      rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1 :=
  grant i

def SlicePermits (rights : Rights) (s : Slice) (i : Nat) : Prop :=
  match i with
  | 8 => rights.read (s.state + s.cursor + 4#64) 4
  | 10 => rights.read (s.state + s.cursor + 96#64) 8
  | 12 => rights.read (s.state + s.cursor + 104#64) 8
  | 14 => rights.read (s.state + s.cursor + 112#64) 8
  | _ => True

def SliceLocated (rights : Rights) (base : Val) (s : Slice) : List Nat → Prop
  | [] => True
  | i :: rest =>
    i < offsets.length ∧ s.pc = base + BitVec.ofNat 64 offsets[i]! ∧ SlicePermits rights s i ∧
    ImageLoaded base s.memory ∧ s.status = none ∧ SliceLocated rights base (op s i) rest

private theorem located_of_slice (rights : Rights) (base : Val) (s : Cpu)
    (code : CodeRights rights base) (path : List Nat)
    (covered : ∀ i ∈ path, 6 ≤ i ∧ i ≤ 19)
    (location : SliceLocated rights base (slice s) path) : Located rights base s path := by
  induction path generalizing s with
  | nil => exact True.intro
  | cons i rest ih =>
    obtain ⟨bound, pc, grant, image, running, tail⟩ := location
    have valid : i < 23 := bound
    obtain ⟨lo, hi⟩ := covered i (by simp)
    have permit : permits rights s i := by
      have sites : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
      rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact grant
    refine ⟨bound, pc, permit, image, running, ?_, ?_⟩
    · rw [show s.rip = _ from pc]
      exact code ⟨i, valid⟩
    · apply ih (stepEffect s i) (fun j h => covered j (by simp [h]))
      rw [slice_step s i lo hi]
      exact tail

set_option linter.unusedSimpArgs false in
theorem segment_located (rights : Rights) (base : Val) (s : Cpu)
    (pc : s.rip = base + 28#64) (branches : Branches base) (running : s.ms = none)
    (image : ImageLoaded base s.mem) (code : CodeRights rights base)
    (phase : s.regs.rcx ≠ 0#64 → rights.read (s.regs.rdi + s.regs.rax + 4#64) 4)
    (peer : s.regs.rcx ≠ 0#64 → rights.read (s.regs.rdi + s.regs.rax + 96#64) 8)
    (high : s.regs.rcx ≠ 0#64 → rights.read (s.regs.rdi + s.regs.rax + 104#64) 8)
    (family : s.regs.rcx ≠ 0#64 → rights.read (s.regs.rdi + s.regs.rax + 112#64) 8) :
    Located rights base s (scanSegment s).sites := by
  have atLoop := branches.loop
  have atAdvance := branches.advance
  have atFinish := branches.finish
  have dataPhase (count : s.regs.rcx ≠ 0#64) : rights.read (s.regs.rdi + (s.regs.rax + 4#64)) 4 := by
    simpa [BitVec.add_assoc] using phase count
  have dataPeer (count : s.regs.rcx ≠ 0#64) : rights.read (s.regs.rdi + (s.regs.rax + 96#64)) 8 := by
    simpa [BitVec.add_assoc] using peer count
  have dataHigh (count : s.regs.rcx ≠ 0#64) : rights.read (s.regs.rdi + (s.regs.rax + 104#64)) 8 := by
    simpa [BitVec.add_assoc] using high count
  have dataFamily (count : s.regs.rcx ≠ 0#64) : rights.read (s.regs.rdi + (s.regs.rax + 112#64)) 8 := by
    simpa [BitVec.add_assoc] using family count
  unfold scanSegment segmentSites
  try dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split)
  all_goals try dsimp only
  all_goals apply located_of_slice rights base s code _ (by simp <;> omega)
  all_goals simp only [record, loopKey, BitVec.add_assoc] at *
  all_goals try
    have lookupNe8 : s.regs.r8 ≠ s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 96#64)) :=
      Ne.symm (by with_reducible assumption)
  all_goals try
    have lookupEq8 : s.regs.r8 = s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 96#64)) := by
      apply Classical.byContradiction
      intro unequal
      exact (show ¬ (s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 96#64)) ≠ s.regs.r8)
        from by with_reducible assumption) (Ne.symm unequal)
  all_goals try
    have lookupNe10 : s.regs.r10 ≠ s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 104#64)) :=
      Ne.symm (by with_reducible assumption)
  all_goals try
    have lookupEq10 : s.regs.r10 = s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 104#64)) := by
      apply Classical.byContradiction
      intro unequal
      exact (show ¬ (s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 104#64)) ≠ s.regs.r10)
        from by with_reducible assumption) (Ne.symm unequal)
  all_goals try
    have lookupNe11 : s.regs.r11 ≠ s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 112#64)) :=
      Ne.symm (by with_reducible assumption)
  all_goals try
    have lookupEq11 : s.regs.r11 = s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 112#64)) := by
      apply Classical.byContradiction
      intro unequal
      exact (show ¬ (s.mem.readSize .q (s.regs.rdi + (s.regs.rax + 112#64)) ≠ s.regs.r11)
        from by with_reducible assumption) (Ne.symm unequal)
  all_goals simp [SliceLocated, SlicePermits, opWith, slice, offsets, BitVec.add_assoc, pc, backOffset, *]

end Libp2p.IpCount.X86_64
