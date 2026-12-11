import Proofs.PeerRISCV64Schedule
import Proofs.SlotRISCV64Equal

noncomputable section

namespace Libp2p.Peer.RISCV64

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

set_option maxRecDepth 3000 in
private theorem wrapper_data {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s)
    {i : Fin 28} {a : Address} {n : Nat}
    (active : i ∈ beforeCall ∨ i ∈ afterCall c p s)
    (data : (wrapperEvent c i).data = some (a, n)) :
    (n = 8 ∧ (c.readable a ∨ c.frameWord a ∨ a = c.output)) ∨
      (n = 4 ∧ a = c.gateAddress ∧ c.raw ≠ 0 ∧ Span c.state a 4) := by
  unfold wrapperEvent at data
  split at data <;> simp only [Option.some.injEq, Prod.mk.injEq] at data
  all_goals try contradiction
  all_goals rcases data with ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, Or.inr (Or.inl (c.slotWord 7))⟩
  · exact .inl ⟨rfl, Or.inr (Or.inl (c.slotWord 7))⟩
  · exact .inl ⟨rfl, Or.inr (Or.inl (c.slotWord 3))⟩
  · exact .inl ⟨rfl, Or.inr (Or.inl (c.slotWord 3))⟩
  · exact .inl ⟨rfl, Or.inr (Or.inl (c.slotWord 4))⟩
  · exact .inl ⟨rfl, Or.inr (Or.inl (c.slotWord 4))⟩
  · exact .inl ⟨rfl, Or.inl (Or.inr (Or.inl rfl))⟩
  · exact .inl ⟨rfl, Or.inr (Or.inl (show c.frameWord c.descriptor from ⟨0, by simp⟩))⟩
  · exact .inl ⟨rfl, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exact .inl ⟨rfl, Or.inr (Or.inl (c.slotWord 1))⟩
  · exact .inl ⟨rfl, Or.inr (Or.inl (c.slotWord 2))⟩
  · exact .inl ⟨rfl, Or.inr (Or.inl (c.slotWord 5))⟩
  · rename_i gateSite
    have live : c.raw ≠ 0#64 := by
      intro absent
      have inside : i = (18 : Fin 28) := Fin.ext gateSite
      subst i
      simp [beforeCall, afterCall, gateSites, absent] at active
    exact .inr ⟨rfl, rfl, live, gate_span b live⟩
  · exact .inl ⟨rfl, Or.inr (Or.inr rfl)⟩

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
    exact ⟨rfl, Or.inr (Or.inl (c.slotWord 1))⟩
  · rcases data with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inr (Or.inl (c.slotWord 2))⟩
  · rcases data with ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inr (Or.inl (show c.frameWord c.descriptor from ⟨0, by simp⟩))⟩
  · rename_i site
    rcases data with ⟨rfl, rfl⟩
    have inside : Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table := by
      by_cases ruled : Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table
      · exact ruled
      · exfalso
        simp [Slot.RISCV64.path, ruled, Fin.ext_iff, site] at member <;> omega
    obtain ⟨offset, fit, aligned, address⟩ := Slot.indexed_offset (leafCall c).table
      (valid_slot boundary.geometry) ((leafCall c).handle p s) inside
    exact ⟨rfl, .inl (.inr (.inr (.inr (.inr
      ⟨offset, fit, aligned, congrArg (c.node + ·) address⟩))))⟩
  · rcases data with ⟨rfl, rfl⟩
    exact ⟨rfl, .inr (.inl (c.slotWord 5))⟩
  · contradiction

private theorem authorized {c : Call} {p : Mapping} {s : Machine} (boundary : Boundary c p s)
    {e : Event} (member : e ∈ trace c p s) {a : Address} {n : Nat}
    (data : (e.exposed c).data = some (a, n)) :
    (n = 8 ∧ (c.readable a ∨ c.frameWord a ∨ a = c.output)) ∨
      (n = 4 ∧ a = c.gateAddress ∧ c.raw ≠ 0 ∧ Span c.state a 4) := by
  simp only [trace, List.mem_append] at member
  rcases member with (before | leaf) | after
  · obtain ⟨i, active, rfl⟩ := List.mem_map.mp before
    exact wrapper_data boundary (.inl active) data
  · obtain ⟨obs, inside, rfl⟩ := List.mem_map.mp leaf
    obtain ⟨i, active, rfl⟩ := List.mem_map.mp inside
    exact .inl (leaf_data boundary active data)
  · obtain ⟨i, active, rfl⟩ := List.mem_map.mp after
    exact wrapper_data boundary (.inr active) data

private theorem gateTrace_eq {c : Call} {p q : Mapping} {s t : Machine} (b : Boundary c p s)
    (handle : (leafCall c).handle p s = (leafCall c).handle q t)
    (header : Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table →
      (leafCall c).header p s = (leafCall c).header q t) :
    gateSites c p s = gateSites c q t := by
  by_cases absent : c.raw = 0#64
  · simp [gateSites, absent]
  · have lookup : c.raw =
        (if Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table then
          if Slot.isLive ((leafCall c).header p s) ((leafCall c).handle p s) then
            Slot.offsetWord (leafCall c).table ((leafCall c).handle p s) else 0
         else 0) := (b.initialRaw.trans (Slot.lookup_word _ (valid_slot b.geometry) ((leafCall c).headerAt p s)
           ((leafCall c).handle p s)).symm)
    have indexed : Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table := by
      by_cases valid : Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table
      · exact valid
      · rw [if_neg valid] at lookup
        exact (absent lookup).elim
    rw [if_pos indexed] at lookup
    have offset : c.raw = Slot.offsetWord (leafCall c).table ((leafCall c).handle p s) := by
      split at lookup
      · exact lookup
      · exact (absent lookup).elim
    have h := header indexed
    have same : gateWord c p s = gateWord c q t := by
      unfold gateWord
      rw [high32_bytes, high32_bytes]
      unfold Slot.RISCV64.Call.header Slot.RISCV64.Call.headerAt at h
      rw [← handle, ← offset] at h
      have sameBytes : mappedBytes (p.view s) (c.node + c.raw) 8 =
          mappedBytes (q.view t) (c.node + c.raw) 8 := h
      rw [sameBytes]
    simp only [gateSites, same]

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
        (safe w hw).2 c.out (by simp [Call.loans]) _ (output_span entry.1 i hi))).trans output
  · intro c p q s t left right handle header
    obtain ⟨a, ran, _⟩ := traced_execution left
    obtain ⟨b, other, _⟩ := traced_execution right
    refine ⟨a, b, ran.serial, other.serial, ?_⟩
    simp only [trace, afterCall, leafTrace_eq handle header, gateTrace_eq left.1 handle header]
  · intro c p s entry
    obtain ⟨final, run, stable, _, _, _, zero, output, frame⟩ := traced_execution entry
    exact ⟨final, run.serial, zero, stable, output, frame⟩
  · refine ⟨?_, Slot.RISCV64.equal.timing.1, ?_⟩
    · rfl
    · intro c p s entry
      obtain ⟨final, run, _⟩ := traced_execution entry
      refine ⟨final, run.serial, ?_⟩
      have count : (gateSites c p s).length =
          2 + (if c.raw = 0#64 then 0 else if gateWord c p s = 1#64 then 5 else 6) := by
        by_cases absent : c.raw = 0#64 <;> by_cases live : gateWord c p s = 1#64 <;>
          simp [gateSites, absent, live] <;> decide
      by_cases inside : Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table <;>
        by_cases generation : Slot.low32 ((leafCall c).header p s) = Slot.high32 ((leafCall c).handle p s) <;>
        by_cases live : Slot.high32 ((leafCall c).header p s) = 0 <;>
        simp only [trace, leafTrace, afterCall, Slot.RISCV64.path, inside, generation, live,
          if_true, if_false, List.length_append, List.length_map, count, beforeCall,
          List.length_cons, List.length_nil] <;> omega
  · intro c p s entry
    obtain ⟨final, run, stable, _, _, _, _, _, _⟩ := traced_execution entry
    exact ⟨final, run.serial, stable.tags, stable.effects, stable.cycles, stable.choices⟩

end Libp2p.Peer.RISCV64
