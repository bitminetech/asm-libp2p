import Proofs.ConnPendingX86_64Steps
import Models.ConnPendingX86_64Contract

namespace Libp2p.ConnPending.X86_64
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

def Located (rights : Rights) (base : Val) (s : Cpu) : List Nat → Prop
  | [] => True
  | i :: rest =>
      i < offsets.length ∧ s.rip = base + BitVec.ofNat 64 offsets[i]! ∧ permits rights s i ∧
      ImageLoaded base s.mem ∧ s.ms = none ∧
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
    obtain ⟨bound, pc, permit, image, live, next⟩ := left
    exact ⟨bound, pc, permit, image, live, ih next right⟩


open Libp2p.VarintPut.X86_64 (Region)
open Libp2p.VarintLength.X86_64 (writeN_outside)
set_option linter.unusedSimpArgs false
theorem Located.firstReturn {rights : Rights} {base stop : Val} {s : Cpu} {path : List Nat}
    (code : CodeRights rights base) (ready : Located rights base s path) (finishes : (roll s path).rip = stop)
    (outside : ∀ i ∈ offsets, base + BitVec.ofNat 64 i ≠ stop) :
    FirstReturn rights base stop s (eventPath s path) (roll s path) := by
  induction path generalizing s with
  | nil => exact .done s finishes
  | cons i rest ih =>
    obtain ⟨bound, pc, permits, loaded, live, next⟩ := ready
    have bound20 : i < 38 := bound
    have offset : offsets[i]! ∈ offsets := by rw [getElem!_pos offsets i bound]; exact List.getElem_mem bound
    have hit := fetch_site base s i bound loaded (by simpa only [getElem!_pos offsets i bound] using pc)
    have before : s.rip ≠ stop := pc ▸ outside _ offset
    exact .next ⟨i, bound20⟩ before live hit permits (by rw [pc]; exact code ⟨i, bound20⟩)
      (by change FirstReturn rights base stop (step instructions[i]! s) _ _
          rw [getElem!_pos instructions i (show i < instructions.length from bound20)]
          have effect : step instructions[i] s = stepEffect s i := instruction_effect ⟨i, bound20⟩ s live
          exact effect.symm ▸ ih next finishes)

private theorem preservedStep (s : Cpu) (back : Val) (i : Nat) (bound : i < 38) :
    Preserved s (stepEffectWith back s i) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Preserved, stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setRipChecked, Cpu.setRip,
      Cpu.setFlags, Cpu.setReg, Cpu.undefBit, Regs.set, Cpu.halt]
  all_goals (try split) <;> (try split) <;> (try cases h : s.ms) <;> simp_all

theorem Preserved.trans {a b c : Cpu} (ab : Preserved a b) (bc : Preserved b c) : Preserved a c := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩ := ab
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ := bc
  exact ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5,b6.trans a6,b7.trans a7,
    b8.trans a8,b9.trans a9,b10.trans a10,b11.trans a11,b12.trans a12⟩

theorem Located.preserved {rights : Rights} {base : Val} {s : Cpu} {path : List Nat}
    (ready : Located rights base s path) : Preserved s (roll s path) := by
  induction path generalizing s with
  | nil => simp [roll, Preserved]
  | cons i rest ih =>
    obtain ⟨bound, _, _, _, _, tail⟩ := ready
    exact (preservedStep s backDelta i bound).trans (ih tail)

theorem patchOutside (m : Mem) (p value a : Val) (apart : ¬Region p 8 a) :
    (m.writeSize .q p value).read a = m.read a :=
  writeN_outside _ _ _ _ _ (fun i hi eq => apart ⟨i, hi, eq⟩)

end Libp2p.ConnPending.X86_64
