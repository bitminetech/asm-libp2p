import Requirements.QuicNeedARM64Equal
import Proofs.QuicNeedARM64
import Proofs.QuicNeedARM64Concurrency

namespace Libp2p.QuicNeed.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm write64_outside)

set_option linter.unusedSimpArgs false in
private theorem pathFacts (tag : Addr) :
    (path tag).length = stepsFor tag ∧ (∀ i ∈ path tag, i < 27) ∧ (7 ∈ path tag → tag = 7) := by
  by_cases a : tag = 1#64
  · simp [path, stepsFor, a] <;> decide
  by_cases b : tag = 7#64
  · simp [path, stepsFor, b] <;> decide
  by_cases c : tag = 2#64
  · simp [path, stepsFor, c] <;> decide
  by_cases d : tag = 3#64
  · simp [path, stepsFor, d] <;> decide
  by_cases e : tag = 4#64
  · simp [path, stepsFor, e] <;> decide
  by_cases f : tag = 5#64
  · simp [path, stepsFor, f] <;> decide
  · simp [path, stepsFor, a, b, c, d, e, f] <;> decide

private theorem lengthTrace (base : Addr) (s : State) :
    (callTrace base s).length = stepsFor (kind s) := by
  simpa [callTrace] using (pathFacts (kind s)).1

private theorem trace_member {base s event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin 27, i.val ∈ path (kind s) ∧
      event = traceAt base (s.readReg64 .x0) (s.readReg64 .x1) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  exact ⟨⟨i, (pathFacts (kind s)).2.1 i belongs⟩, belongs, eq.symm⟩

private theorem eventAuthorized (base : Addr) (s : State) (entry : Entry base s) (event : Access)
    (member : event ∈ callTrace base s) (p : Addr) (n : Nat) (data : event.2 = some (p, n)) :
    ∀ i : Fin n, Authorized s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨index, belongs, rfl⟩ := trace_member member
  obtain ⟨available, valid, _⟩ := entry.valid
  have header := valid.headerFits
  have inside (offset : Nat) (fit : offset + 8 ≤ (size s).toNat) (i : Fin 8) :
      Authorized s (s.readReg64 .x0 + BitVec.ofNat 64 offset + BitVec.ofNat 64 i.val) := by
    exact .inl ⟨⟨offset + i.val, by omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩
  dsimp [traceAt] at data
  split at data
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact inside 8 header
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    intro i
    exact .inl ⟨⟨i.val, by omega⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    rename_i atSeven
    have stream : kind s = 7 := (pathFacts (kind s)).2.2 (atSeven ▸ belongs)
    have layout : Valid available 7 (size s).toNat (count s).toNat := by simpa [stream] using valid
    have fit := layout.streamPayloadFits
    exact inside 24 (by omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact fun i => .inr ⟨i, rfl⟩
  · contradiction

private theorem patches_preserve (s : State) (writes : List (Addr × BitVec 8)) (address : Addr)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.cells address = s.mem.cells address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells address = _
    rw [ih _ (fun z member => separate z (List.mem_cons_of_mem _ member))]
    change (s.mem.write8 w.1 w.2).cells address = _
    simp [Memory.write8, separate w List.mem_cons_self]

section
attribute [local irreducible] Program.evalInst program

private theorem observed_deterministic (base : Addr) {s l r : State} {i j : Access}
    (left : ObservedStep (program base) s l i) (right : ObservedStep (program base) s r j) :
    l = r := by
  cases left with
  | @exec leftInst _ leftFetch _ _ =>
    cases right with
    | @exec rightInst _ rightFetch _ _ =>
      have same := Option.some.inj (leftFetch.symm.trans rightFetch)
      rw [same]

private theorem retirement_deterministic (base : Addr) {s l r : State} {events : List Access}
    (left : Retires (program base) events s l) (right : Retires (program base) events s r) :
    l = r := by
  induction left generalizing r with
  | done => cases right; rfl
  | next step tail ih =>
    cases right with
    | next other rest =>
      have same := observed_deterministic base step other
      cases same
      exact ih rest
end

private theorem tracePreserved {s final : State} (stable : ambient final = ambient s) :
    final.trace = s.trace := by
  change (ambient final).trace = (ambient s).trace
  exact congrArg State.trace stable

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨final, run, mem, status, _, _, _, _, _⟩ := executes base s entry
    exact ⟨final, run, status, mem, by rw [mem]; exact read64_after_write64 _ _ _⟩
  · intro base s entry
    obtain ⟨final, run, _, _, pc, sp, status, keep, regs⟩ := executes base s entry
    exact ⟨final, run, pc, sp, status, regs, keep⟩
  · intro base s entry
    obtain ⟨final, run, mem, _⟩ := executes base s entry
    refine ⟨final, run, ?_, ?_, eventAuthorized base s entry⟩
    · intro a outside
      rw [mem]
      exact write64_outside _ _ _ _ (fun i hit => outside ⟨i, hit⟩)
    · intro a
      rw [mem]
      simp only [referenceMemory, Memory.write64, write8_perm]
  · intro base s entry
    obtain ⟨final, run, _, _, pc, _⟩ := executes base s entry
    refine ⟨final, run, pc, fun other actual => retirement_deterministic base actual run, ?_, ?_⟩
    · intro event member
      obtain ⟨i, _, rfl⟩ := trace_member member
      exact (entry.returnOutside i).symm
    · rw [lengthTrace]
      unfold stepsFor
      repeat
        first | decide | split
  · intro base s entry slots length permit
    obtain ⟨final, run, mem, _⟩ := executes base s entry
    refine ⟨final, run, mem, retires_schedule run slots length ?_ ?_, ?_⟩
    · intro w member event part j
      obtain ⟨i, _, rfl⟩ := trace_member part
      intro bad
      apply (permit w member).2
      left
      exact ⟨⟨4 * i.val + j.val, by omega⟩, by
        simpa [traceAt, BitVec.ofNat_add, BitVec.add_assoc] using bad.symm⟩
    · intro w member event part p n known j neq
      have authorized := eventAuthorized base s entry event part p n known j
      rw [neq] at authorized
      exact (permit w member).2 (.inr (.inl authorized))
    · intro i
      dsimp only
      rw [patches_preserve, mem]
      intro w member neq
      exact (permit w member).2 (.inr (.inl (.inr ⟨i, neq.symm⟩)))
  · intro base s t se te a b _ tag
    obtain ⟨sf, sr, _⟩ := executes base s se
    obtain ⟨tf, tr, _⟩ := executes base t te
    exact ⟨sf, tf, sr, tr, by simp only [callTrace, a, b, tag]⟩
  · intro base s entry
    obtain ⟨final, run, mem, status, _, _, _, keep, _⟩ := executes base s entry
    exact ⟨final, run, mem, status, keep, tracePreserved keep⟩
  · intro base s entry
    obtain ⟨final, run, _⟩ := executes base s entry
    exact ⟨final, run, lengthTrace base s⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, _, keep, _⟩ := executes base s entry
    exact ⟨final, run, tracePreserved keep, keep⟩

end Libp2p.QuicNeed.ARM64
