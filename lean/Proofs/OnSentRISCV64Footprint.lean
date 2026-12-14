import Proofs.OnSentRISCV64Execution

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 24}

theorem wrapperData (e : Entry c p s) {a : Address} {n : Nat}
    (data : (expected c p s i).data = some (a,n)) : n = 8 ∧ c.readable a := by
  unfold expected at data
  have change : (c.change p s).map (fun v => (c.stateWord v.address, (8 : Nat))) = some (a,n) →
      n = 8 ∧ c.readable a := by
    intro result
    cases h : c.change p s with
    | none => rw [h] at result; contradiction
    | some v =>
      rw [h, Option.map_some] at result
      cases Option.some.inj result
      obtain ⟨_, _, _, al, fits⟩ := update_slot (input := c.request p s) (words := c.wordsAt p s) h e.geometry
      exact ⟨rfl, .inr (.inr (.inr ⟨_,fits,al,rfl⟩))⟩
  split at data
  all_goals first
    | exact change data
    | contradiction
    | cases Option.some.inj data
      first
        | exact ⟨rfl, slot_read c 7⟩
        | exact ⟨rfl, slot_read c 4⟩
        | exact ⟨rfl, slot_read c 5⟩
        | exact ⟨rfl, slot_read c 6⟩
        | exact ⟨rfl, .inr (.inr (.inl rfl))⟩

theorem footprint (e : Entry c p s) {event : Event} (member : event ∈ fullTrace c p s)
    {a : Address} {n : Nat} (data : (event.exposed c).data = some (a,n)) :
    n = 8 ∧ c.readable a := by
  simp only [fullTrace, List.mem_append] at member
  rcases member with (front | nested) | back
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp front
    exact wrapperData (i := k) e data
  · obtain ⟨inner, present, rfl⟩ := List.mem_map.mp nested
    obtain ⟨m, call⟩ := setup_run e
    have checked : Conn.RISCV64.Entry c.lookup p m :=
      ⟨nested_boundary e call, call.loaded.lookup, call.loaded.slot⟩
    rw [invocationTrace e call] at present
    obtain ⟨_, _, _, _, all⟩ := Conn.RISCV64.equal.memorySafety _ _ _ checked
    obtain ⟨width, parts⟩ := all inner present a n data
    refine ⟨width, ?_⟩
    rcases parts with read | frame | out
    · exact headingRead e.geometry _ read
    · exact .inl (nestedWord frame)
    · rw [out]
      exact slot_read c 6
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp back
    exact wrapperData (i := k) e data

end Libp2p.OnSent.RISCV64
