import Requirements.SeenArgsKeepARM64Equal
import Proofs.SeenArgsKeepARM64Concurrency

namespace Libp2p.SeenArgsKeep.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 read64_write64_disjoint write64_outside write8_perm StepsN)

private theorem trace_member {base s event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin 7, event =
      eventAt base (s.readReg64 .x0) (s.readReg64 .x1) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, eq.symm⟩
  simp [path] at belongs
  omega

private theorem accesses (base : BitVec 64) (s : State) (event)
    (member : event ∈ callTrace base s) (p : BitVec 64) (width : Nat) (known : event.2 = some (p, width))
    (i : Fin width) :
    InBytes (p + BitVec.ofNat 64 i.val) (s.readReg64 .x0) 16 ∨
      InBytes (p + BitVec.ofNat 64 i.val) (s.readReg64 .x1) 16 := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inl ⟨⟨8 + i.val, by omega⟩, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inl ⟨⟨i.val, by omega⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inr ⟨⟨i.val, by omega⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inr ⟨⟨8 + i.val, by omega⟩, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
  · contradiction

private theorem retains_permissions (s : State) (a : BitVec 64) :
    (referenceMemory s).perm a = s.mem.perm a := by
  simp only [referenceMemory, offsetMemory, Memory.write64, write8_perm]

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

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨zero, mem, _, _, _, _, _⟩ := refinement base s entry
    refine ⟨finalState base s, observed_steps base s entry, zero, mem, ?_, ?_, ?_⟩
    · rw [mem, referenceMemory, read64_write64_disjoint, offsetMemory, read64_after_write64]
      intro i j eq
      rw [BitVec.add_assoc, BitVec.add_right_inj] at eq
      change BitVec.ofNat 64 i.val = 8#64 + BitVec.ofNat 64 j.val at eq
      rw [← BitVec.ofNat_add (n := 64) (x := 8) (y := j.val)] at eq
      have same := congrArg BitVec.toNat eq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i.val < 2^64 by omega),
        Nat.mod_eq_of_lt (show 8 + j.val < 2^64 by omega)] at same
      omega
    · rw [mem, referenceMemory, read64_after_write64]
    · intro extent valid
      exact (index_bounds _ _ valid).2.2.2.2.2
  · intro base s entry
    obtain ⟨_, _, pc, live, sp, _, regs⟩ := refinement base s entry
    exact ⟨finalState base s, observed_steps base s entry, pc, sp, live.trans entry.running.symm, regs⟩
  · intro base s entry
    have mem := (refinement base s entry).2.1
    refine ⟨finalState base s, observed_steps base s entry, ?_, ?_, accesses base s⟩
    · intro a outside
      rw [mem, referenceMemory, write64_outside _ _ _ _ (fun i hit =>
        outside ⟨⟨8 + i.val, by omega⟩, by simpa [BitVec.ofNat_add, BitVec.add_assoc] using hit⟩)]
      exact write64_outside _ _ _ _ (fun i hit => outside ⟨⟨i.val, by omega⟩, hit⟩)
    · intro a
      rw [mem, retains_permissions]
  · intro base s entry
    have actual := actual_steps base s entry
    refine ⟨finalState base s, observed_steps base s entry, actual,
      (refinement base s entry).2.2.1, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    exact (entry.returnOutside i).symm
  · intro base s entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, rfl⟩ := trace_member observed
      intro hit
      let byte : Fin 28 := ⟨4 * i.val + j.val, by omega⟩
      apply (peers w member).2
      left
      exact ⟨byte, by simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
        (p : BitVec 64) (n : Nat) (present : event.2 = some (p, n)) (i : Fin n) :
        p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      rcases hit ▸ accesses base s event observed p n present i with h | h
      · exact (peers w member).2 (.inr (.inl h))
      · exact (peers w member).2 (.inr (.inr (.inl h)))
    have run := observed_steps base s entry
    have mem := (refinement base s entry).2.1
    refine ⟨finalState base s, run, mem, retires_schedule run slots size code data, ?_⟩
    intro i
    dsimp only
    rw [write_cells _ _ _ (fun w member hit => (peers w member).2 (.inr (.inr (.inl ⟨i, hit.symm⟩)))), mem]
  · intro base s t es et header output _
    exact ⟨finalState base s, finalState base t, observed_steps base s es, observed_steps base t et,
      by simp [callTrace, header, output]⟩
  · intro base s entry
    obtain ⟨zero, mem, _, _, _, frame, _⟩ := refinement base s entry
    exact ⟨finalState base s, observed_steps base s entry, mem, zero, frame⟩
  · exact ⟨by decide +kernel, fun base s entry =>
      ⟨finalState base s, observed_steps base s entry, actual_steps base s entry⟩⟩
  · intro base s entry
    have frame := (refinement base s entry).2.2.2.2.2.1
    have traceSame : (ambient (finalState base s)).trace = (ambient s).trace := congrArg State.trace frame
    exact ⟨finalState base s, observed_steps base s entry, traceSame, frame⟩

end Libp2p.SeenArgsKeep.ARM64
