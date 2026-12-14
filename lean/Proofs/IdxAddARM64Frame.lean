import Proofs.IdxAddARM64Steps

namespace Libp2p.IdxAdd.ARM64
open Arm64

def roll (s : State) : List Nat → State
  | [] => s
  | i :: rest => roll (stepEffect s i) rest

def Located (base : Word) (s : State) : List Nat → Prop
  | [] => True
  | i :: tail =>
    i < instructions.length ∧ s.pc = base + BitVec.ofNat 64 (4 * i) ∧
    permitted s instructions[i]! ∧ HasImage base s.mem ∧ s.status = .Running ∧
    Located base (stepEffect s i) tail

theorem Located.retirement {base : Word} {s : State} {path : List Nat}
    (h : Located base s path) :
    VarintLength.ARM64.StepsN (program base) path.length s (roll s path) := by
  induction path generalizing s with
  | nil => exact .refl _
  | cons i path ih =>
    obtain ⟨within, pc, permit, image, running, rest⟩ := h
    have wordBound : i < words.length := within
    have fetched := fetch_instruction image ⟨i, wordBound⟩
    have effect := instruction_effect base ⟨i, within⟩ s
    rw [getElem!_pos instructions i within] at permit
    have step : (program base).evalInst instructions[i] s = stepEffect s i := effect permit
    exact .step (.exec running (by simpa only [pc] using fetched))
      (by rw [step]; exact ih rest)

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

theorem write32_outside (m : Memory) (p a : Word) (v : BitVec 32)
    (apart : ∀ j : Fin 4, a ≠ p + BitVec.ofNat 64 j.val) :
    (m.write32 p v).cells a = m.cells a := by
  have h0 := apart 0
  have h1 := apart 1
  have h2 := apart 2
  have h3 := apart 3
  change a ≠ p + 0#64 at h0
  change a ≠ p + 1#64 at h1
  change a ≠ p + 2#64 at h2
  change a ≠ p + 3#64 at h3
  simp only [BitVec.add_zero] at h0
  simp [Memory.write32, Memory.write8, h0, h1, h2, h3]

theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩

set_option linter.unusedSimpArgs false
open Libp2p.VarintLength.ARM64 (ambient)
private theorem no_callee_reg (s : State) (i : Nat) (r : BitVec 5)
    (saved : r ∉ ([0, 1, 2, 3, 4, 5, 6] : List (BitVec 5))) :
    (stepEffect s i).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at saved
  change r ≠ 0#5 ∧ r ≠ 1#5 ∧ r ≠ 2#5 ∧ r ≠ 3#5 ∧ r ≠ 4#5 ∧ r ≠ 5#5 ∧ r ≠ 6#5 at saved
  unfold stepEffect
  split <;> try split
  all_goals simp [ARM64.load, ARM64.write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.x10, State.advancePC, State.setPC, State.setPState,
    State.setMem, State.readReg64, State.writeReg64, RegFile.write, RegFile.read, *,
    saved.1, saved.2.1, saved.2.2.1, saved.2.2.2.1,
    saved.2.2.2.2.1, saved.2.2.2.2.2.1, saved.2.2.2.2.2.2]

private theorem ambient_reg (s : State) (r : BitVec 5) (value : Word) :
    ambient (s.writeReg64 (.gpr r) value) = ambient s := by
  by_cases zr : r = 31#5 <;> simp [ambient, State.writeReg64, zr]

private theorem ambient_step (s : State) (i : Nat) : ambient (stepEffect s i) = ambient s := by
  have adv (st : State) : ambient st.advancePC = ambient st := rfl
  have pc (st : State) (v : Word) : ambient (st.setPC v) = ambient st := rfl
  have flags (st : State) (v : PState) : ambient (st.setPState v) = ambient st := rfl
  have memory (st : State) (v : Memory) : ambient (st.setMem v) = ambient st := rfl
  unfold stepEffect
  split <;> try split
  all_goals simp [ARM64.load, ARM64.write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.x10,
    adv, pc, flags, memory, ambient_reg]

theorem abi_roll (s : State) (path : List Nat) :
    ambient (roll s path) = ambient s ∧
    ∀ r : BitVec 5, r ∉ ([0, 1, 2, 3, 4, 5, 6] : List (BitVec 5)) →
      (roll s path).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction path generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons i path ih =>
    exact ⟨(ih _).1.trans (ambient_step s i), fun r saved =>
      ((ih _).2 r saved).trans (no_callee_reg s i r saved)⟩


theorem address (p : Word) (i : Nat) :
    p + (BitVec.ofNat 64 i <<< (2 : Nat)) = slot p i := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, slot, BitVec.ofNat_mul]
  rfl

end Libp2p.IdxAdd.ARM64
