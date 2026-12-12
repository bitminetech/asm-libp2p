import Requirements.HashX86_64Equal
import Proofs.HashX86_64
import Proofs.HashX86_64Concurrency

namespace Libp2p.Hash.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites writeN_outside)

set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem loopLength (i n : Nat) : (loopSites i n).length = 5 + 8 * n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [loopSites, ih]; omega

private theorem loopFacts (i n : Nat) (site : Nat × Nat)
    (member : site ∈ loopSites i n) : site.1 < 14 ∧ (site.1 = 5 → site.2 < i + n) := by
  obtain ⟨site, index⟩ := site
  induction n generalizing i with
  | zero => simp [loopSites] at member; omega
  | succ n ih =>
    simp only [loopSites, List.mem_append] at member
    rcases member with first | rest
    · simp at first; omega
    · have facts := ih (i + 1) rest
      exact ⟨facts.1, fun byte => by have bound := facts.2 byte; omega⟩

private theorem onTrace (b : List UInt8) (site : Nat × Nat)
    (member : site ∈ [0, 1, 2].map (·, 0) ++ loopSites 0 b.length) :
    site.1 < 14 ∧ (site.1 = 5 → site.2 < b.length) := by
  obtain ⟨n, index⟩ := site
  rcases List.mem_append.mp member with first | rest
  · simp at first; omega
  · simpa only [Nat.zero_add] using loopFacts 0 b.length (n, index) rest

private theorem accesses (base : Addr) (s : Cpu) (b : List UInt8) (event : Event)
    (member : event ∈ callTrace base s b) (direction : Bool) (p : Addr) (width : Nat)
    (present : (direction, p, width) ∈ event.2) (j : Fin width) :
    if direction then WriteAllowed s (atByte p j.val) else ReadAllowed s b (atByte p j.val) := by
  obtain ⟨site, membership, rfl⟩ := List.mem_map.mp member
  have facts := onTrace b site membership
  dsimp only [eventAt] at present
  split at present
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
    exact .inr (.inl ⟨j, rfl⟩)
  · rename_i payload
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
    exact .inl ⟨⟨site.2, facts.2 payload⟩, by simp [atByte]⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
    exact ⟨j, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
    exact .inr (.inr ⟨j, rfl⟩)
  · contradiction

private theorem frame_memory (s : Cpu) (b : List UInt8) (a : Addr)
    (outside : ¬ WriteAllowed s a) : (referenceMemory s b).read a = s.mem.read a := by
  apply writeN_outside
  intro i bound eq
  exact outside ⟨⟨i, bound⟩, eq⟩

private theorem toRuns {base : Addr} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) : Runs base events.length s t := by
  induction run with
  | done => exact .refl _
  | next one rest ih =>
    cases one with
    | exec index live fetched => exact .step live fetched ih

private theorem deterministic (base : Addr) {n : Nat} {s left right : Cpu}
    (l : Runs base n s left) (r : Runs base n s right) : left = right := by
  induction l generalizing right with
  | refl => cases r; rfl
  | step _ fetchL _ ih =>
    cases r with
    | step _ fetchR rest =>
      have same := Option.some.inj (fetchL.symm.trans fetchR)
      subst same
      exact ih rest

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s b e
    obtain ⟨final, run, state⟩ := execute base s b e
    exact ⟨final, run, state.status, state.mem⟩
  · intro base s b e
    obtain ⟨final, run, state⟩ := execute base s b e
    exact ⟨final, run, state.pc, state.sp, state.running, state.gpr⟩
  · intro base s b e
    obtain ⟨final, run, state⟩ := execute base s b e
    have mem := state.mem
    exact ⟨final, run, mem, accesses base s b, fun a outside => mem ▸ frame_memory s b a outside⟩
  · intro base s b e
    obtain ⟨final, run, state⟩ := execute base s b e
    have actual := toRuns run
    refine ⟨final, run, actual, state.pc, fun _ other => deterministic base other actual, ?_⟩
    intro event member
    obtain ⟨site, onPath, rfl⟩ := List.mem_map.mp member
    have bound := (onTrace b site onPath).1
    have fit : site.1 < offsets.length := bound
    have off := e.returnOutside offsets[site.1] (List.getElem_mem fit)
    have get : offsets[site.1]! = offsets[site.1] := by simp [getElem!_pos, fit]
    simpa only [eventAt, get] using off.symm
  · intro base s b e slots size peers
    have code (w) (member : w ∈ slots.flatten) (i : Nat) (bound : i < image.length) :
        base + BitVec.ofNat 64 i ≠ w.1 := fun hit => (peers w member).2 (.inl ⟨⟨i, bound⟩, hit.symm⟩)
    have data (w) (member : w ∈ slots.flatten) (event) (onPath : event ∈ callTrace base s b)
        (direction : Bool) (p : Addr) (n : Nat) (present : (direction, p, n) ∈ event.2)
        (j : Nat) (bound : j < n) : p + BitVec.ofNat 64 j ≠ w.1 := by
      intro hit
      have allowed := accesses base s b event onPath direction p n present ⟨j, bound⟩
      cases direction with
      | false => exact (peers w member).2 (.inr (.inl (hit ▸ allowed)))
      | true => exact (peers w member).2 (.inr (.inr (hit ▸ allowed)))
    obtain ⟨final, run, state⟩ := execute base s b e
    exact ⟨final, run, state.mem, state.status, retires_schedule run slots size code data⟩
  · intro base s t b c es et rdi rsi rdx rsp count
    obtain ⟨sf, sr, _⟩ := execute base s b es
    obtain ⟨tf, tr, _⟩ := execute base t c et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have eq : eventAt base s = eventAt base t := by
      funext site
      unfold eventAt
      split <;> simp [rdi, rsi, rdx, rsp]
    simp [callTrace, count, eq]
  · intro base s b e
    obtain ⟨final, run, state⟩ := execute base s b e
    exact ⟨final, run, state.mem, state.status, state.env⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s b e
    obtain ⟨final, run, _⟩ := execute base s b e
    refine ⟨final, run, toRuns run, ?_⟩
    simp only [callTrace, List.length_map, List.length_append]
    change 3 + (loopSites 0 b.length).length ≤ _
    rw [loopLength]
    omega
  · intro base s b e
    obtain ⟨final, run, state⟩ := execute base s b e
    exact ⟨final, run, state.running, state.env⟩

end Libp2p.Hash.X86_64
