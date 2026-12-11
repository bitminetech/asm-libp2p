import Proofs.StreamHandleRISCV64Schedule
import Proofs.HandleRISCV64Equal

noncomputable section

namespace Libp2p.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Encoding)
open VarintLength.RISCV64 (applyPeerWrites_regs mappedBytes_peers)

variable [placement : Placement]

omit placement in
private theorem encoding_eq {x y : Encoding} (same : Handle.RISCV64.Encoding.fetchResult x =
    Handle.RISCV64.Encoding.fetchResult y) : x = y := by
  cases x <;> cases y <;> simp_all [Handle.RISCV64.Encoding.fetchResult]

private theorem Step.unique {c : Call} {s t u : Machine} {event : Event}
    (first : Step c event s t) (second : Step c event s u) : t = u := by
  cases first with
  | wrapper _ fetched _ =>
    cases second with
    | wrapper _ fetched' _ =>
      exact (EStateM.Result.ok.inj (fetched.2.2.2.symm.trans fetched'.2.2.2)).2
  | leaf _ run =>
    cases second with
    | leaf _ run' =>
      obtain ⟨site, _, _, _, fetch, decode, retired, _⟩ := run.site
      obtain ⟨site', _, _, _, fetch', decode', retired', _⟩ := run'.site
      have same := encoding_eq (EStateM.Result.ok.inj (fetch.symm.trans fetch')).1
      rw [same] at decode retired
      have instr := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
      rw [instr] at retired
      exact (EStateM.Result.ok.inj (retired.symm.trans retired')).2

private theorem Retires.unique {c : Call} {s t u : Machine} {events : List Event}
    (first : Retires c events s t) (second : Retires c events s u) : t = u := by
  induction first generalizing u with
  | done => cases second; rfl
  | step edge _ ih =>
    cases second with
    | step edge' tail' =>
      cases edge.unique edge'
      exact ih tail'

private theorem wrapper_data {c : Call} {i : Fin 16} {a : Address} {n : Nat}
    (data : (wrapperEvent c i).data = some (a, n)) : n = 8 ∧ c.readable a := by
  unfold wrapperEvent at data
  split at data <;> simp only [Option.some.injEq, Prod.mk.injEq] at data
  · rcases data with ⟨rfl, rfl⟩; exact ⟨rfl, .inr (.inr (.inl rfl))⟩
  · rcases data with ⟨rfl, rfl⟩; exact ⟨rfl, .inr (.inr (.inl rfl))⟩
  · rcases data with ⟨rfl, rfl⟩; exact ⟨rfl, .inl rfl⟩
  · rcases data with ⟨rfl, rfl⟩; exact ⟨rfl, .inr (.inr (.inr (.inl rfl)))⟩
  · rcases data with ⟨rfl, rfl⟩; exact ⟨rfl, .inr (.inl rfl)⟩
  · rcases data with ⟨rfl, rfl⟩; exact ⟨rfl, .inr (.inr (.inr (.inr (.inl rfl))))⟩
  · rcases data with ⟨rfl, rfl⟩; exact ⟨rfl, .inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩

  · contradiction

private theorem leaf_data {c : Call} {i : Fin 14} {a : Address} {n : Nat}
    (data : (Handle.RISCV64.expectedEvent (leafCall c) i).data = some (a, n)) :
    n = 8 ∧ (c.readable a ∨ a = c.output) := by
  unfold Handle.RISCV64.expectedEvent at data
  split at data <;> simp only [Option.some.injEq, Prod.mk.injEq] at data
  · rcases data with ⟨rfl, rfl⟩; exact ⟨rfl, .inl (.inr (.inr (.inr (.inl rfl))))⟩
  · rcases data with ⟨rfl, rfl⟩; exact ⟨rfl, .inl (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  · rcases data with ⟨rfl, rfl⟩; exact ⟨rfl, .inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
  · rcases data with ⟨rfl, rfl⟩
    have fit := (Libp2p.Slot.record_range c.pick.table c.pick.valid c.pick.inside).2.2.1
    have aligned := (Libp2p.Slot.record_range c.pick.table c.pick.valid c.pick.inside).2.1
    exact ⟨rfl, .inl (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨Libp2p.Slot.recordOffset c.pick.table c.pick.index, by omega, aligned, rfl⟩))))))⟩
  · rcases data with ⟨rfl, rfl⟩; exact ⟨rfl, .inr rfl⟩

  · contradiction

private theorem authorized {c : Call} {e : Event} (member : e ∈ trace c) {a : Address} {n : Nat}
    (data : (e.exposed c).data = some (a, n)) : n = 8 ∧ (c.readable a ∨ a = c.output) := by
  simp only [trace, List.mem_append] at member
  rcases member with (before | leaf) | after
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp before
    exact (wrapper_data data).imp id Or.inl
  · obtain ⟨obs, inside, rfl⟩ := List.mem_map.mp leaf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp inside
    exact leaf_data data
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp after
    exact (wrapper_data data).imp id Or.inl

theorem equal : Equal requirements := by
  constructor
  · intro c p s entry
    obtain ⟨final, run, _, _, _, _, zero, output, frame⟩ := traced_execution entry
    exact ⟨final, run.serial, zero, output, frame⟩
  · intro c p s entry
    obtain ⟨final, run, stable, pc, link, stack, _, _, _⟩ := traced_execution entry
    exact ⟨final, run.serial, pc, link, stack, stable.registers⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, _, _, _, _, frame⟩ := traced_execution entry
    exact ⟨final, run.serial, frame, stable.ordinary, fun _ member _ _ data => authorized member data⟩
  · intro c p s entry
    obtain ⟨final, run, _, pc, _, _, _, _, _⟩ := traced_execution entry
    exact ⟨final, run.serial, pc, fun _ other => other.unique run.serial⟩
  · intro c p s entry slots size safe
    obtain ⟨final, run, _, pc, _, _, zero, output, _⟩ := traced_execution entry
    refine ⟨final, run.serial, run.schedule slots size safe, ?_, ?_, ?_⟩
    · simpa only [applyPeerWrites_regs] using pc
    · simpa only [applyPeerWrites_regs] using zero
    · exact (mappedBytes_peers p final c.output 8 slots.flatten (fun w hw i hi =>
        (safe w hw).2 c.out (by simp [Call.loans]) _ (entry.1.outputSpan i hi))).trans output
  · intro c p q s t left right
    obtain ⟨a, ran, _⟩ := traced_execution left
    obtain ⟨b, other, _⟩ := traced_execution right
    exact ⟨a, b, ran.serial, other.serial⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, _, _, zero, output, frame⟩ := traced_execution entry
    exact ⟨final, run.serial, zero, stable, output, frame⟩
  · refine ⟨?_, Handle.RISCV64.equal.timing.1, ?_⟩
    · rfl
    · intro c p s entry
      obtain ⟨final, run, _⟩ := traced_execution entry
      exact ⟨final, run.serial, rfl⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, _, _, _, _, _⟩ := traced_execution entry
    exact ⟨final, run.serial, stable.tags, stable.effects, stable.cycles, stable.choices⟩

end Libp2p.StreamHandle.RISCV64
