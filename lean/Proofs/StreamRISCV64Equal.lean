import Proofs.StreamRISCV64Schedule
import Proofs.SlotRISCV64Equal

noncomputable section

namespace Libp2p.Stream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Slot.RISCV64 (Encoding)
open VarintLength.RISCV64 (applyPeerWrites_regs mappedBytes_peers)

variable [placement : Placement]

omit placement in
private theorem encoding_eq {x y : Encoding} (same : Slot.RISCV64.Encoding.fetchResult x =
    Slot.RISCV64.Encoding.fetchResult y) : x = y := by
  cases x <;> cases y <;> simp_all [Slot.RISCV64.Encoding.fetchResult]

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

private theorem wrapper_data {c : Call} {i : Fin 15} {a : Address} {n : Nat}
    (data : (wrapperEvent c i).data = some (a, n)) : n = 8 ∧ (c.readable a ∨ c.frameWord a) := by
  unfold wrapperEvent at data
  split at data <;> simp only [Option.some.injEq, Prod.mk.injEq] at data
  all_goals solve
    | rcases data with ⟨rfl, rfl⟩
      exact ⟨rfl, by simp [Call.readable, Call.frameWord]⟩
    | contradiction

private theorem leaf_data {c : Call} {p : Mapping} {s : Machine}
    (boundary : Boundary c p s) {i : Fin 22} (member : i ∈ Slot.RISCV64.path (leafCall c) p s)
    {a : Address} {n : Nat}
    (data : (Slot.RISCV64.expectedEvent (leafCall c) p s i).data = some (a, n)) :
    n = 8 ∧ (c.readable a ∨ c.frameWord a ∨ a = c.output) := by
  unfold Slot.RISCV64.expectedEvent at data
  split at data <;> simp only [Option.some.injEq, Prod.mk.injEq] at data
  · rcases data with ⟨rfl, rfl⟩
    exact ⟨rfl, .inl (.inl rfl)⟩
  · rcases data with ⟨rfl, rfl⟩
    exact ⟨rfl, .inr (.inl (.inr (.inl rfl)))⟩
  · rcases data with ⟨rfl, rfl⟩
    exact ⟨rfl, .inr (.inl (.inr (.inr (.inl rfl))))⟩
  · rcases data with ⟨rfl, rfl⟩
    exact ⟨rfl, .inr (.inl (.inl rfl))⟩
  · rename_i site
    rcases data with ⟨rfl, rfl⟩
    have inside : Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table := by
      by_cases ruled : Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table
      · exact ruled
      · exfalso
        simp [Slot.RISCV64.path, ruled, Fin.ext_iff, site] at member <;> omega
    obtain ⟨offset, fit, aligned, address⟩ := Slot.indexed_offset (leafCall c).table
      (valid_slot boundary.geometry) ((leafCall c).handle p s) inside
    exact ⟨rfl, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨offset, fit, aligned, congrArg (c.node + ·) address⟩)))))))⟩
  · rcases data with ⟨rfl, rfl⟩
    exact ⟨rfl, .inr (.inr rfl)⟩
  · contradiction

private theorem authorized {c : Call} {p : Mapping} {s : Machine} (boundary : Boundary c p s)
    {e : Event} (member : e ∈ trace c p s) {a : Address} {n : Nat}
    (data : (e.exposed c).data = some (a, n)) :
    n = 8 ∧ (c.readable a ∨ c.frameWord a ∨ a = c.output) := by
  simp only [trace, List.mem_append] at member
  rcases member with (before | leaf) | after
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp before
    exact (wrapper_data data).imp id (Or.imp_right Or.inl)
  · obtain ⟨obs, inside, rfl⟩ := List.mem_map.mp leaf
    obtain ⟨i, active, rfl⟩ := List.mem_map.mp inside
    exact leaf_data boundary active data
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp after
    exact (wrapper_data data).imp id (Or.imp_right Or.inl)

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
    exact ⟨final, run.serial, frame, stable.ordinary, fun _ member _ _ data => authorized entry.1 member data⟩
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
  · intro c p q s t left right handle header
    obtain ⟨a, ran, _⟩ := traced_execution left
    obtain ⟨b, other, _⟩ := traced_execution right
    refine ⟨a, b, ran.serial, other.serial, ?_⟩
    rw [trace, trace, leafTrace_eq handle header]
  · intro c p s entry
    obtain ⟨final, run, stable, _, _, _, zero, output, frame⟩ := traced_execution entry
    exact ⟨final, run.serial, zero, stable, output, frame⟩
  · refine ⟨?_, Slot.RISCV64.equal.timing.1, ?_⟩
    · rfl
    · intro c p s entry
      obtain ⟨final, run, _⟩ := traced_execution entry
      refine ⟨final, run.serial, ?_⟩
      change (trace c p s).length = 15 + (if Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table then
        if Slot.low32 ((leafCall c).header p s) = Slot.high32 ((leafCall c).handle p s) then
          if Slot.high32 ((leafCall c).header p s) = 0 then 21 else 22
        else 19 else 9)
      by_cases inside : Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table <;>
        by_cases generation : Slot.low32 ((leafCall c).header p s) = Slot.high32 ((leafCall c).handle p s) <;>
        by_cases live : Slot.high32 ((leafCall c).header p s) = 0 <;>
        simp only [trace, leafTrace, Slot.RISCV64.path, inside, generation, live, if_true, if_false,
          List.length_append, List.length_map] <;> decide +kernel
  · intro c p s entry
    obtain ⟨final, run, stable, _, _, _, _, _, _⟩ := traced_execution entry
    exact ⟨final, run.serial, stable.tags, stable.effects, stable.cycles, stable.choices⟩

end Libp2p.Stream.RISCV64
