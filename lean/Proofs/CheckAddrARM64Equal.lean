import Requirements.CheckAddrARM64Equal
import Proofs.CheckAddrARM64
import Proofs.CheckAddrARM64Concurrency

namespace Libp2p.CheckAddr.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm StepsN)

private theorem trace_member {base s event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin 10, event =
      eventAt base (s.readReg64 .x0) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, eq.symm⟩
  simp [path] at belongs
  omega

private theorem field_access (s : State) (offset : Nat) (fits : offset + 8 ≤ addressBytes)
    (i : Fin 8) : InAddress s (field s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [field, BitVec.ofNat_add, BitVec.add_assoc]

private theorem accesses (base : BitVec 64) (s : State) (event)
    (member : event ∈ callTrace base s) (p : BitVec 64) (width : Nat)
    (known : event.2 = some (p, width)) (i : Fin width) :
    InAddress s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    simpa [field] using field_access s 0 (by decide) i
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact field_access s 8 (by decide) i
  · contradiction

set_option linter.unusedSimpArgs false in
private theorem steps_deterministic (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
      have unique {a b c : State} (left : Step (program base) a b)
          (right : Step (program base) a c) : b = c := by
        cases left <;> cases right <;> simp_all [noHooks]
      have same := unique one other
      subst same
      exact ih tail

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨final, _, run, result, _⟩ := executes base s entry
    exact ⟨final, run, result⟩
  · intro base s entry
    obtain ⟨final, _, run, _, pc, sp, live, _, _, _, regs⟩ := executes base s entry
    exact ⟨final, run, pc, sp, live, regs⟩
  · intro base s entry
    obtain ⟨final, _, run, _, _, _, _, _, mem, _, _⟩ := executes base s entry
    exact ⟨final, run, mem, accesses base s⟩
  · intro base s entry
    obtain ⟨final, actual, run, _, pc, _, _, _, _, _, _⟩ := executes base s entry
    refine ⟨final, run, actual, pc, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    exact (entry.returnOutside i).symm

  · intro base s entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, rfl⟩ := trace_member observed
      intro hit
      let byte : Fin 40 := ⟨4 * i.val + j.val, by omega⟩
      apply (peers w member).2
      left
      exact ⟨byte, by simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
        (p : BitVec 64) (n : Nat) (present : event.2 = some (p, n)) (i : Fin n) :
        p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      exact (peers w member).2 (.inr (hit ▸ accesses base s event observed p n present i))
    obtain ⟨final, _, run, result, _, _, _, _, mem, _, _⟩ := executes base s entry
    exact ⟨final, run, mem, result, retires_schedule run slots size code data⟩
  · intro base s t es et state _
    obtain ⟨sf, _, sr, _⟩ := executes base s es
    obtain ⟨tf, _, tr, _⟩ := executes base t et
    exact ⟨sf, tf, sr, tr, by simp [callTrace, state]⟩
  · intro base s entry
    obtain ⟨final, _, run, zero, _, _, _, _, mem, frame, _⟩ := executes base s entry
    exact ⟨final, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨final, steps, run, _, _, _, _, _, _, _, _⟩ := executes base s entry
    exact ⟨final, run, steps, rfl⟩
  · intro base s entry
    obtain ⟨final, _, run, _, _, _, _, trace, _, frame, _⟩ := executes base s entry
    exact ⟨final, run, trace, frame⟩

end Libp2p.CheckAddr.ARM64
