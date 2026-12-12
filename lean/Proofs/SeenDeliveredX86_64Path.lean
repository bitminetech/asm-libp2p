import Proofs.SeenDeliveredX86_64Slice
import Models.SeenDeliveredX86_64Contract

namespace Libp2p.SeenDelivered.X86_64
open X86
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

def Located (rights : Rights) (base : Val) (s : Cpu) : List Nat → Prop
  | [] => True
  | i :: rest =>
      i < offsets.length ∧ s.rip = base + BitVec.ofNat 64 offsets[i]! ∧ permits rights s i ∧
      ImageLoaded base s.mem ∧ s.ms = none ∧
      (∀ j : Fin instructions[i]!.len, rights.execute (s.rip + BitVec.ofNat 64 j.val) 1) ∧
      Located rights base (stepEffect s i) rest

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

def sliceRoll (s : Slice) : List Nat → Slice
  | [] => s
  | i :: path => sliceRoll (op s i) path

theorem slice_roll (s : Cpu) (path : List Nat) (bound : ∀ i ∈ path, i < 15) :
    slice (roll s path) = sliceRoll (slice s) path := by
  induction path generalizing s with
  | nil => rfl
  | cons i path ih =>
    rw [roll, sliceRoll, ih _ (fun j member => bound j (by simp [member])),
      slice_step s i (bound i (by simp))]

theorem sliceRoll_append (s : Slice) (front back : List Nat) :
    sliceRoll s (front ++ back) = sliceRoll (sliceRoll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i front ih => exact ih _

def sliceEvent (s : Slice) (i : Nat) : Observation :=
  ⟨s.pc, instructions[i]!.len,
    match i with
    | 0 => some (s.key + 8, 8)
    | 1 => some (s.key, 8)
    | 4 => some (s.cursor, 2)
    | 14 => some (s.stack, 8)
    | _ => none,
    if i = 10 ∨ i = 12 then some (s.output, 8) else none⟩

def sliceEvents (s : Slice) : List Nat → List Observation
  | [] => []
  | i :: path => sliceEvent s i :: sliceEvents (op s i) path

def slicePermits (rights : Rights) (s : Slice) : Nat → Prop
  | 0 => rights.read (s.key + 8) 8
  | 1 => rights.read s.key 8
  | 4 => rights.read s.cursor 2
  | 10 | 12 => rights.write s.output 8
  | 14 => rights.read s.stack 8
  | _ => True

def sliceLocated (rights : Rights) (base : Val) (s : Slice) : List Nat → Prop
  | [] => True
  | i :: path =>
    i < offsets.length ∧ s.pc = base + BitVec.ofNat 64 offsets[i]! ∧ slicePermits rights s i ∧
      ImageLoaded base s.memory ∧ s.status = none ∧ sliceLocated rights base (op s i) path

theorem slice_located {rights : Rights} {base : Val} {s : Cpu} {path : List Nat}
    (h : sliceLocated rights base (slice s) path) (code : CodeRights rights base) :
    Located rights base s path := by
  induction path generalizing s with
  | nil => exact trivial
  | cons i path ih =>
    obtain ⟨inside, pc, permit, image, running, tail⟩ := h
    have view : slice (stepEffect s i) = op (slice s) i := slice_step s i inside
    have granted : permits rights s i := by
      have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
          i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by
        have h : i < 15 := inside
        omega
      rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact permit
    exact ⟨inside, pc, granted, image, running, (by rw [show s.rip = _ from pc]; exact code ⟨i,inside⟩),
      ih (view ▸ tail)⟩

theorem slice_events (s : Cpu) (path : List Nat) (bound : ∀ i ∈ path, i < 15) :
    eventPath s path = sliceEvents (slice s) path := by
  induction path generalizing s with
  | nil => rfl
  | cons i path ih =>
    have equal : observationAt s i = sliceEvent (slice s) i := by
      have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
          i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by
        have h := bound i List.mem_cons_self
        omega
      rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [eventPath, sliceEvents, equal, ih _ (fun j h => bound j (by simp [h])),
      slice_step s i (bound i (by simp))]

theorem sliceLocated.append {rights : Rights} {base : Val} {s : Slice} {front back : List Nat}
    (left : sliceLocated rights base s front)
    (right : sliceLocated rights base (sliceRoll s front) back) :
    sliceLocated rights base s (front ++ back) := by
  induction front generalizing s with
  | nil => exact right
  | cons i front ih =>
    obtain ⟨inside, pc, grant, code, live, tail⟩ := left
    exact ⟨inside, pc, grant, code, live, ih tail right⟩

theorem sliceEvents_append (s : Slice) (front back : List Nat) :
    sliceEvents s (front ++ back) = sliceEvents s front ++ sliceEvents (sliceRoll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i front ih => simp only [List.cons_append, sliceEvents, sliceRoll, ih]

theorem bounded_sites (key : Val) (slots : List (BitVec 16)) :
    ∀ i ∈ scanSites key slots, i < 15 := by
  induction slots with
  | nil => simp [scanSites]
  | cons slot rest ih =>
    intro i member
    simp only [scanSites] at member
    split at member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · rcases List.mem_append.mp member with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        omega
      · exact ih i h

end Libp2p.SeenDelivered.X86_64
