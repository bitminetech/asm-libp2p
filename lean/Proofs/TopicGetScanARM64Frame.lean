import Proofs.TopicFindARM64Frame
import Models.TopicGetScanARM64Contract

namespace Libp2p.TopicGet.Scan.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient)
open Libp2p.TopicFind
open Libp2p.TopicFind.ARM64 (stepEffect load write)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem instruction_effect (base : Word) (i : Fin 30) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i,hi⟩ := i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact TopicFind.ARM64.instruction_effect base 0 s grant
  · exact TopicFind.ARM64.instruction_effect base 1 s grant
  · exact TopicFind.ARM64.instruction_effect base 2 s grant
  · exact TopicFind.ARM64.instruction_effect base 3 s grant
  · exact TopicFind.ARM64.instruction_effect base 4 s grant
  · exact TopicFind.ARM64.instruction_effect base 5 s grant
  · exact TopicFind.ARM64.instruction_effect base 6 s grant
  · exact TopicFind.ARM64.instruction_effect base 7 s grant
  · exact TopicFind.ARM64.instruction_effect base 8 s grant
  · exact TopicFind.ARM64.instruction_effect base 9 s grant
  · exact TopicFind.ARM64.instruction_effect base 10 s grant
  · exact TopicFind.ARM64.instruction_effect base 11 s grant
  · exact TopicFind.ARM64.instruction_effect base 12 s grant
  · exact TopicFind.ARM64.instruction_effect base 13 s grant
  · exact TopicFind.ARM64.instruction_effect base 14 s grant
  · exact TopicFind.ARM64.instruction_effect base 15 s grant
  · exact TopicFind.ARM64.instruction_effect base 16 s grant
  · exact TopicFind.ARM64.instruction_effect base 17 s grant
  · exact TopicFind.ARM64.instruction_effect base 18 s grant
  · exact TopicFind.ARM64.instruction_effect base 19 s grant
  · exact TopicFind.ARM64.instruction_effect base 20 s grant
  · exact TopicFind.ARM64.instruction_effect base 21 s grant
  · exact TopicFind.ARM64.instruction_effect base 22 s grant
  · exact TopicFind.ARM64.instruction_effect base 23 s grant
  · exact TopicFind.ARM64.instruction_effect base 24 s grant
  · exact TopicFind.ARM64.instruction_effect base 25 s grant
  · exact TopicFind.ARM64.instruction_effect base 26 s grant
  · exact TopicFind.ARM64.instruction_effect base 27 s grant
  · exact TopicFind.ARM64.instruction_effect base 28 s grant
  · exact TopicFind.ARM64.instruction_effect base 29 s grant

def roll (s : State) : List Nat → State
  | [] => s
  | i :: rest => roll (stepEffect s i) rest

def Located (base : Word) (s : State) : List Nat → Prop
  | [] => True
  | i :: tail =>
    i < instructions.length ∧ s.pc = base + BitVec.ofNat 64 (4 * i) ∧
    permitted s instructions[i]! ∧ HasImage base s.mem ∧ s.status = .Running ∧
    Located base (stepEffect s i) tail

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

theorem observe_append (s : State) (a b : List Nat) :
    observePath s (a ++ b) = observePath s a ++ observePath (roll s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.cons_append, observePath, roll, ih]

private theorem original_roll (s : State) (path : List Nat) :
    roll s path = TopicFind.ARM64.roll s path := by
  induction path generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih _

theorem abi_roll (s : State) (path : List Nat) :
    ambient (roll s path) = ambient s ∧
    ∀ r : BitVec 5, r ∉ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (BitVec 5)) →
      (roll s path).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [original_roll]
  exact TopicFind.ARM64.abi_roll s path

end Libp2p.TopicGet.Scan.ARM64
