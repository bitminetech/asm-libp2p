import Requirements.BackoffSecsARM64Equal
import Proofs.BackoffSecsARM64Concurrency
import Proofs.BackoffSecs

namespace Libp2p.BackoffSecs.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm StepsN)

private theorem trace_member {base s event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin 15, event =
      traceAt base (s.readReg64 .x0) (s.readReg64 .x1) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, eq.symm⟩
  exact List.mem_range.mp belongs

private theorem accesses (base : BitVec 64) (s : State) (event)
    (member : event ∈ callTrace base s) (p : BitVec 64) (width : Nat) (known : event.2 = some (p, width))
    (i : Fin width) :
    InBytes (p + BitVec.ofNat 64 i.val) (s.readReg64 .x0) 8 ∨
      InBytes (p + BitVec.ofNat 64 i.val) (s.readReg64 .x1) 8 := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [traceAt] at known
  split at known
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inl ⟨i, rfl⟩
  · split at known
    · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
      exact .inr ⟨i, rfl⟩
    · contradiction

private theorem retains_permissions (s : State) (a : BitVec 64) :
    (referenceMemory s).perm a = s.mem.perm a := by
  simp only [referenceMemory, Memory.write64, write8_perm]

private theorem write_cells (s : State) (writes : List (BitVec 64 × BitVec 8)) (address : BitVec 64)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.cells address = s.mem.cells address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells address = _
    rw [ih (patchState s w.1 w.2) (fun w member => separate w (List.mem_cons_of_mem _ member))]
    change (s.mem.write8 w.1 w.2).cells address = _
    simp [Memory.write8, separate w (List.mem_cons_self)]

private theorem execution (base : BitVec 64) (s : State) (entry : Entry base s) :
    ∃ out, Run base s out ∧ out.mem = referenceMemory s ∧ out.readReg64 .x0 = 0 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ ambient out = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 3#5, 4#5] → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  have separated (i : Fin 15) (j : Fin 4) (k : Fin 8) :
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ s.readReg64 .x1 + BitVec.ofNat 64 k.val := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using
      (Ne.symm (entry.codeSeparate k ⟨4 * i.val + j.val, by omega⟩))
  obtain ⟨out, run, mem, zero, pc, sp, status, frame, regs⟩ :=
    executes base s entry.pc entry.loaded entry.running entry.inputReadable entry.outputWritable separated
  have word : roundedWord (milliseconds s) = result s := by
    apply BitVec.eq_of_toNat_eq
    rw [roundedWord_reference, result, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (result_fits _ (milliseconds s).isLt)]
  exact ⟨out, run, by simpa only [referenceMemory, ← word, milliseconds] using mem,
    zero, pc, sp, status, frame, regs⟩

private theorem actual_steps {p : Program} {s t : State} {trace : List Access}
    (run : Retires p trace s t) : StepsN p trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec running fetched _ _ => exact .step (.exec running fetched) ih

set_option linter.unusedSimpArgs false in
private theorem deterministic (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) : left = right := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  induction a generalizing right with
  | refl => cases b; rfl
  | step one _ ih =>
    cases b with
    | step other tail =>
      apply ih
      have oneStep {a l r : State} (x : Step (program base) a l) (y : Step (program base) a r) : l = r := by
        cases x <;> cases y <;> simp_all [noHooks]
      exact (oneStep one other).symm ▸ tail

private theorem result_exact (s : State) : (result s).toNat = seconds (milliseconds s).toNat := by
  exact Nat.mod_eq_of_lt (result_fits _ (milliseconds s).isLt)

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨out, run, mem, zero, _⟩ := execution base s entry
    refine ⟨out, run, zero, mem, ?_, result_exact s⟩
    rw [mem, referenceMemory, read64_after_write64]
  · intro base s entry
    obtain ⟨out, run, _, _, pc, sp, status, _, regs⟩ := execution base s entry
    exact ⟨out, run, pc, sp, status, regs⟩
  · intro base s entry
    obtain ⟨out, run, mem, _⟩ := execution base s entry
    refine ⟨out, run, ?_, ?_, accesses base s⟩
    · intro a outside
      rw [mem]
      exact Libp2p.VarintLength.ARM64.write64_outside _ _ _ _ (fun i hit => outside ⟨i, hit⟩)
    · intro a
      rw [mem, retains_permissions]
  · intro base s entry
    obtain ⟨out, run, _, _, pc, _⟩ := execution base s entry
    have actual : StepsN (program base) 15 s out := actual_steps run
    refine ⟨out, run, actual, pc, fun _ steps => deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    exact (entry.returnOutside i).symm
  · intro base s entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, rfl⟩ := trace_member observed
      intro hit
      let byte : Fin 60 := ⟨4 * i.val + j.val, by omega⟩
      apply (peers w member).2
      left
      exact ⟨byte, by simpa [traceAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
        (p : BitVec 64) (n : Nat) (present : event.2 = some (p, n)) (i : Fin n) :
        p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      rcases hit ▸ accesses base s event observed p n present i with h | h
      · exact (peers w member).2 (.inr (.inl h))
      · exact (peers w member).2 (.inr (.inr (.inl h)))
    obtain ⟨out, run, mem, _⟩ := execution base s entry
    refine ⟨out, run, mem, retires_schedule run slots size code data, ?_⟩
    intro i
    dsimp only
    rw [write_cells _ _ _ (fun w member hit => (peers w member).2 (.inr (.inr (.inl ⟨i, hit.symm⟩)))), mem]
  · intro base s t es et input output _
    obtain ⟨so, sr, _⟩ := execution base s es
    obtain ⟨to, tr, _⟩ := execution base t et
    exact ⟨so, to, sr, tr, by simp only [callTrace, input, output]⟩
  · intro base s entry
    obtain ⟨out, run, mem, zero, _, _, _, frame, _⟩ := execution base s entry
    exact ⟨out, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨out, run, _⟩ := execution base s entry
    exact ⟨out, run, actual_steps run⟩
  · intro base s entry
    obtain ⟨out, run, _, _, _, _, _, frame, _⟩ := execution base s entry
    have trace : (ambient out).trace = (ambient s).trace := congrArg State.trace frame
    exact ⟨out, run, trace, frame⟩

end Libp2p.BackoffSecs.ARM64
