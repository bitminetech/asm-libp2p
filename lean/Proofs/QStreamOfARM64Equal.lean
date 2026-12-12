import Requirements.QStreamOfARM64Equal
import Proofs.QStreamOfARM64
import Proofs.QStreamOfARM64Concurrency

namespace Libp2p.QStreamOf.ARM64
open Arm64
open QStreamBind (stateStartField stateCountField mapField)
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites StepsN write64_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem path_bound (q : Lookup) {i : Nat} (member : i ∈ path q) : i < 23 := by
  by_cases hk : q.key < q.geometry.count <;> by_cases hi : q.index.toNat < q.geometry.count <;>
    by_cases hl : q.live = 0#32 <;> by_cases hh : q.id = q.handle <;>
    simp [path, hk, hi, hl, hh, List.mem_append] at member <;> omega

private theorem map_site (q : Lookup) (member : 7 ∈ path q) : q.key < q.geometry.count := by
  by_cases h : q.key < q.geometry.count
  · exact h
  · simp [path, h] at member

private theorem record_site (q : Lookup) {site : Nat} (atRecord : site = 14 ∨ site = 16)
    (member : site ∈ path q) : q.index.toNat < q.geometry.count := by
  by_cases h : q.index.toNat < q.geometry.count
  · exact h
  · by_cases inside : q.key < q.geometry.count <;>
      rcases atRecord with rfl | rfl <;> simp [path, inside, h] at member

private theorem state_byte (s : State) (q : Lookup) (offset n : Nat)
    (fits : offset + n ≤ q.extent) (i : Fin n) :
    InState s q (stateAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem accesses (base : Addr) (s : State) (q : Lookup) (event : Access)
    (member : event ∈ callTrace base s q) (direction : Bool) (p : Addr) (width : Nat)
    (present : event.2 = some (direction, p, width)) (i : Fin width) :
    let a := p + BitVec.ofNat 64 i.val
    if direction then InWord a (outputAddr s) else InState s q a ∨ InWord a (inputAddr s) := by
  obtain ⟨site, onPath, rfl⟩ := List.mem_map.mp member
  have header : 2008 ≤ q.geometry.start := q.layout.streams.startAfterHeader
  have table : q.geometry.start + q.geometry.count * 368 ≤ q.extent := q.layout.streams.inState
  dsimp only [eventAt] at present
  split at present
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inr ⟨i, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s q stateCountField 8 (by unfold stateCountField; omega) i)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s q mapField 8 (by unfold mapField; omega) i)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s q _ 4 (q.map_fits (map_site q onPath)).1 i)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s q stateStartField 8 (by unfold stateStartField Libp2p.StreamAt.streamOffsetField; omega) i)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    have fits := (q.record_fits (record_site q (.inl rfl) onPath)).2.1
    exact .inl (state_byte s q _ 4 (by unfold liveField; omega) i)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    have fits := (q.record_fits (record_site q (.inr rfl) onPath)).2.1
    exact .inl (state_byte s q _ 8 (by unfold idField; omega) i)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact ⟨i, rfl⟩
  · contradiction

private theorem toSteps {base : Addr} {s t : State} {events : List Access}
    (run : Retires (program base) events s t) : StepsN (program base) events.length s t := by
  induction run with
  | done => exact .refl _
  | next one rest ih =>
    cases one with
    | exec running fetched leaf grant => exact .step (.exec running fetched) ih

private theorem steps_deterministic (base : Addr) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have noHooks (pc : Addr) : (program base).externAt? pc = none := rfl
      have unique {a b c : State} (left : Step (program base) a b)
          (right : Step (program base) a c) : b = c := by
        cases left <;> cases right <;> simp_all [noHooks]
      have same := unique one other
      subst same
      exact ih tail

private theorem trace_length (base : Addr) (s : State) (q : Lookup) :
    (callTrace base s q).length = (path q).length  := List.length_map _

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s q entry
    obtain ⟨f, run, result, _, _, _, _, mem, _, _⟩ := executes base s q entry
    exact ⟨f, run, result, mem⟩
  · intro base s q entry
    obtain ⟨f, run, _, pc, sp, live, _, _, _, regs⟩ := executes base s q entry
    exact ⟨f, run, pc, sp, live, regs⟩
  · intro base s q entry
    obtain ⟨f, run, _, _, _, _, _, mem, _, _⟩ := executes base s q entry
    refine ⟨f, run, accesses base s q, fun a apart => ?_⟩
    rw [mem]
    exact write64_outside s.mem (outputAddr s) a _ (fun i hit => apart ⟨i, hit⟩)
  · intro base s q entry
    obtain ⟨f, run, _, target, _⟩ := executes base s q entry
    have actual : StepsN (program base) (path q).length s f := trace_length base s q ▸ toSteps run
    refine ⟨f, run, actual, target, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp member
    exact (entry.returnOutside ⟨i, path_bound q onPath⟩).symm
  · intro base s q entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s q) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp observed
      intro hit
      have fit := path_bound q onPath
      let byte : Fin (4 * words.length) := ⟨4 * i + j.val, by change 4 * i + j.val < 92; omega⟩
      apply (peers w member).2
      exact .inl ⟨byte, by simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s q)
        (direction : Bool) (p : Addr) (n : Nat) (present : event.2 = some (direction, p, n)) (i : Fin n) :
        p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      have access := accesses base s q event observed direction p n present i
      apply (peers w member).2
      cases direction
      · rcases access with state | arg
        · exact .inr (.inl (hit ▸ state))
        · exact .inr (.inr (.inl (hit ▸ arg)))
      · exact .inr (.inr (.inr (hit ▸ access)))
    obtain ⟨f, run, result, _, _, _, _, mem, _, _⟩ := executes base s q entry
    exact ⟨f, run, mem, result, retires_schedule run slots size code data⟩
  · intro base s t q r es et state arg out start count map handle index live id
    obtain ⟨sf, sr, _⟩ := executes base s q es
    obtain ⟨tf, tr, _⟩ := executes base t r et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have key : q.key = r.key := congrArg (fun h => QStreamBind.handleSlot h) handle
    have pathEq : path q = path r := by simp [path, key, count, index, live, id, handle]
    have slot : q.slot = r.slot := by simp [Lookup.slot, start, index]
    have mapWord : q.mapWord = r.mapWord := by simp [Lookup.mapWord, map, handle]
    simp only [callTrace, pathEq]
    congr 1
    funext i
    simp [eventAt, stateAddr, state, arg, out, slot, mapWord]
  · intro base s q entry
    obtain ⟨f, run, zero, _, _, _, _, mem, frame, _⟩ := executes base s q entry
    exact ⟨f, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s q entry
    obtain ⟨f, run, _⟩ := executes base s q entry
    refine ⟨f, run, trace_length base s q ▸ toSteps run, ?_⟩
    rw [trace_length]
    by_cases hk : q.key < q.geometry.count <;> by_cases hi : q.index.toNat < q.geometry.count <;>
      by_cases hl : q.live = 0#32 <;> by_cases hh : q.id = q.handle <;> simp [path, hk, hi, hl, hh]
  · intro base s q entry
    obtain ⟨f, run, _, _, _, _, trace, _, frame, _⟩ := executes base s q entry
    exact ⟨f, run, trace, frame⟩

end Libp2p.QStreamOf.ARM64
