import Requirements.IdLessX86_64Equal
import Proofs.IdLessX86_64
import Proofs.IdLessX86_64Concurrency

namespace Libp2p.IdLess.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites writeN_outside)

set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem loopBounds (left right : List UInt8) (i : Nat) :
    (loopSites i left right).length ≤ 14 + 11 * min left.length right.length := by
  induction left generalizing right i with
  | nil => cases right <;> simp [loopSites, finishSites]
  | cons x xs ih =>
    cases right with
    | nil => simp [loopSites, finishSites]
    | cons y ys =>
      have rest := ih ys (i + 1)
      by_cases lt : x.toNat < y.toNat <;> by_cases gt : y.toNat < x.toNat <;>
        simp [loopSites, finishSites, lt, gt, Nat.add_min_add_right] <;> omega

private theorem loopFacts (left right : List UInt8) (i : Nat) (site : Nat × Nat)
    (member : site ∈ loopSites i left right) :
    site.1 < 25 ∧ ((site.1 = 8 ∨ site.1 = 9) → site.2 < i + min left.length right.length) := by
  obtain ⟨site, index⟩ := site
  induction left generalizing right i with
  | nil =>
    cases right <;> simp [loopSites, finishSites] at member <;> omega
  | cons x xs ih =>
    cases right with
    | nil => simp [loopSites, finishSites] at member; omega
    | cons y ys =>
      by_cases lt : x.toNat < y.toNat
      · simp [loopSites, finishSites, lt] at member
        simp only [List.length_cons, Nat.add_min_add_right]
        omega
      · by_cases gt : y.toNat < x.toNat
        · simp [loopSites, finishSites, lt, gt] at member
          simp only [List.length_cons, Nat.add_min_add_right]
          omega
        · simp only [loopSites, lt, gt, if_false, List.mem_append] at member
          simp only [List.length_cons, Nat.add_min_add_right]
          rcases member with first | rest
          · simp at first
            omega
          · obtain ⟨bounded, bytes⟩ := ih ys (i + 1) rest
            exact ⟨bounded, fun payload => by have n := bytes payload; omega⟩

private theorem onTrace (b : Input) (site : Nat × Nat)
    (member : site ∈ [0, 1, 2, 3, 4, 5].map (·, 0) ++ loopSites 0 b.left b.right) :
    site.1 < 25 ∧ ((site.1 = 8 ∨ site.1 = 9) → site.2 < min b.left.length b.right.length) := by
  obtain ⟨n, index⟩ := site
  rcases List.mem_append.mp member with first | rest
  · simp at first
    omega
  · simpa only [Nat.zero_add] using loopFacts b.left b.right 0 (n, index) rest

private theorem accesses (base : Addr) (s : Cpu) (b : Input) (event : Event)
    (member : event ∈ callTrace base s b) (direction : Bool) (p : Addr) (width : Nat)
    (present : (direction, p, width) ∈ event.2) (j : Fin width) :
    if direction then WriteAllowed s (atByte p j.val) else ReadAllowed s b (atByte p j.val) := by
  obtain ⟨site, membership, rfl⟩ := List.mem_map.mp member
  have facts := onTrace b site membership
  dsimp only [eventAt] at present
  split at present
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
    exact .inr (.inr (.inl ⟨j, rfl⟩))
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
    exact .inr (.inr (.inr (.inl ⟨j, rfl⟩)))
  · rename_i shape
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
    have bound := facts.2 (.inl shape)
    have left : site.2 < b.left.length := Nat.lt_of_lt_of_le bound (Nat.min_le_left _ _)
    exact .inl ⟨⟨site.2, left⟩, by simp [atByte]⟩
  · rename_i shape
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
    have bound := facts.2 (.inr shape)
    have right : site.2 < b.right.length := Nat.lt_of_lt_of_le bound (Nat.min_le_right _ _)
    exact .inr (.inl ⟨⟨site.2, right⟩, by simp [atByte]⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
    exact ⟨j, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
    exact .inr (.inr (.inr (.inr ⟨j, rfl⟩)))
  · contradiction

private theorem modelMemory (s : Cpu) (b : Input) : resultMemory s (less b.left b.right) = referenceMemory s b := by
  unfold resultMemory referenceMemory Input.result
  split <;> rfl

private theorem frame_memory (s : Cpu) (b : Input) (a : Addr)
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
    obtain ⟨final, run, state⟩ := executes base s b e
    exact ⟨final, run, state.status, state.mem.trans (modelMemory s b)⟩
  · intro base s b e
    obtain ⟨final, run, state⟩ := executes base s b e
    exact ⟨final, run, state.pc, state.sp, state.running, state.gpr⟩
  · intro base s b e
    obtain ⟨final, run, state⟩ := executes base s b e
    have mem := state.mem.trans (modelMemory s b)
    exact ⟨final, run, mem, accesses base s b, fun a outside => mem ▸ frame_memory s b a outside⟩
  · intro base s b e
    obtain ⟨final, run, state⟩ := executes base s b e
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
    obtain ⟨final, run, state⟩ := executes base s b e
    exact ⟨final, run, state.mem.trans (modelMemory s b), state.status, retires_schedule run slots size code data⟩
  · intro base s t b c es et rdi rsi rdx rcx r8 rsp left right
    obtain ⟨sf, sr, _⟩ := executes base s b es
    obtain ⟨tf, tr, _⟩ := executes base t c et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have eq : eventAt base s = eventAt base t := by
      funext site
      unfold eventAt
      split <;> simp [rdi, rsi, rdx, rcx, r8, rsp]
    simp [callTrace, left, right, eq]
  · intro base s b e
    obtain ⟨final, run, state⟩ := executes base s b e
    exact ⟨final, run, state.mem.trans (modelMemory s b), state.status, state.env⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s b e
    obtain ⟨final, run, _⟩ := executes base s b e
    have bound := loopBounds b.left b.right 0
    refine ⟨final, run, toRuns run, ?_⟩
    simp only [callTrace, List.length_map, List.length_append]
    change 6 + (loopSites 0 b.left b.right).length ≤ _
    omega
  · intro base s b e
    obtain ⟨final, run, state⟩ := executes base s b e
    exact ⟨final, run, state.running, state.env⟩

end Libp2p.IdLess.X86_64
