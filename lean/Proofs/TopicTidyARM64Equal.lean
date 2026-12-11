import Requirements.TopicTidyARM64Equal
import Proofs.TopicTidyARM64Concurrency

namespace Libp2p.TopicTidy.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm StepsN)

private theorem trace_member {base s event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin 11, event =
      eventAt base (s.readReg64 .x0) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, eq.symm⟩
  unfold path at belongs
  split at belongs <;> simp at belongs <;> omega

private theorem accesses (base : BitVec 64) (s : State) (event)
    (member : event ∈ callTrace base s) (p : BitVec 64) (width : Nat) (known : event.2 = some (p, width))
    (i : Fin width) :
    InBytes (p + BitVec.ofNat 64 i.val) (s.readReg64 .x0) 320 := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact ⟨⟨8 + i.val, by omega⟩, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact ⟨⟨312 + i.val, by omega⟩, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact ⟨⟨288 + i.val, by omega⟩, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact ⟨⟨296 + i.val, by omega⟩, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact ⟨⟨i.val, by omega⟩, rfl⟩
  · contradiction

private theorem retains_permissions (s : State) (a : BitVec 64) :
    (referenceMemory s).perm a = s.mem.perm a := by
  unfold referenceMemory
  split <;> simp only [Memory.write64, write8_perm]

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
    refine ⟨finalState base s, observed_steps base s entry, zero, mem, ?_⟩
    rw [mem]
    by_cases h : release s
    · have hm : referenceMemory s = s.mem.write64 (s.readReg64 .x0) 0 := if_pos h
      rw [hm, read64_after_write64]
      exact (if_pos h).symm
    · have hm : referenceMemory s = s.mem := if_neg h
      rw [hm]
      exact (if_neg h).symm
  · intro base s entry
    obtain ⟨_, _, pc, live, sp, _, regs⟩ := refinement base s entry
    exact ⟨finalState base s, observed_steps base s entry, pc, sp, live.trans entry.running.symm, regs⟩
  · intro base s entry
    have mem := (refinement base s entry).2.1
    refine ⟨finalState base s, observed_steps base s entry, ?_, ?_, accesses base s⟩
    · intro a outside
      rw [mem]
      unfold referenceMemory
      split
      · exact Libp2p.VarintLength.ARM64.write64_outside _ _ _ _ (fun i hit => outside ⟨i, hit⟩)
      · rfl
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
      let byte : Fin 44 := ⟨4 * i.val + j.val, by omega⟩
      apply (peers w member).2
      left
      exact ⟨byte, by simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
        (p : BitVec 64) (n : Nat) (present : event.2 = some (p, n)) (i : Fin n) :
        p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      exact (peers w member).2 (.inr (.inl (hit ▸ accesses base s event observed p n present i)))
    have run := observed_steps base s entry
    have mem := (refinement base s entry).2.1
    refine ⟨finalState base s, run, mem, retires_schedule run slots size code data, ?_⟩
    intro i
    dsimp only
    rw [write_cells _ _ _ (fun w member hit => (peers w member).2 (.inr (.inl ⟨⟨i.val, by omega⟩, hit.symm⟩))), mem]
  · intro base s t es et input _ kind
    exact ⟨finalState base s, finalState base t, observed_steps base s es, observed_steps base t et,
      by
        unfold callTrace
        rw [input]
        by_cases h : release s
        · have hs : path s = [0,1,2,3,4,5,6,7,8,9,10] := if_pos h
          have ht : path t = [0,1,2,3,4,5,6,7,8,9,10] := if_pos (kind.mp h)
          rw [hs, ht]
        · have hs : path s = [0,1,2,3,4,5,6,7,9,10] := if_neg h
          have ht : path t = [0,1,2,3,4,5,6,7,9,10] := if_neg (mt kind.mpr h)
          rw [hs, ht]⟩
  · intro base s entry
    obtain ⟨zero, mem, _, _, _, frame, _⟩ := refinement base s entry
    exact ⟨finalState base s, observed_steps base s entry, mem, zero, frame⟩
  · exact ⟨by decide +kernel, fun base s entry =>
      ⟨finalState base s, observed_steps base s entry, actual_steps base s entry⟩⟩
  · intro base s entry
    have frame := (refinement base s entry).2.2.2.2.2.1
    have traceSame : (ambient (finalState base s)).trace = (ambient s).trace := congrArg State.trace frame
    exact ⟨finalState base s, observed_steps base s entry, traceSame, frame⟩

end Libp2p.TopicTidy.ARM64
