import Requirements.EventRoomARM64Equal
import Proofs.EventRoomARM64
import Proofs.EventRoomARM64Concurrency

namespace Libp2p.EventRoom.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm write64_outside)

set_option linter.unusedSimpArgs false

private theorem pathFacts (tag : Addr) :
    (path tag).length = stepsFor tag ∧ (∀ i ∈ path tag, i < 37) ∧
    (∀ i ∈ path tag, i = 6 ∨ i = 8 → tag = 24) ∧ (15 ∈ path tag → tag = 4) := by
  by_cases a : tag = 24#64
  · simp [path, stepsFor, a]
  by_cases b : tag = 4#64
  · simp [path, stepsFor, a, b] <;> decide
  by_cases c : tag = 21#64
  · simp [path, stepsFor, a, b, c] <;> decide
  by_cases d : tag = 6#64
  · simp [path, stepsFor, a, b, c, d] <;> decide
  by_cases e : tag = 3#64
  · simp [path, stepsFor, a, b, c, d, e] <;> decide
  by_cases f : tag = 8#64
  · simp [path, stepsFor, a, b, c, d, e, f] <;> decide
  · simp [path, stepsFor, a, b, c, d, e, f] <;> decide

private theorem lengthTrace (base : Addr) (s : State) :
    (callTrace base s).length = stepsFor (kind s) := by
  simpa [callTrace] using (pathFacts (kind s)).1

private theorem trace_member {base s event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin 37, i.val ∈ path (kind s) ∧ event = traceAt base
      (stateAddress s) (eventAddress s) (quicAddress s) (outputAddress s) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  exact ⟨⟨i, (pathFacts (kind s)).2.1 i belongs⟩, belongs, eq.symm⟩

private theorem eventAuthorized (base : Addr) (s : State) (entry : Entry base s) (event : Access)
    (member : event ∈ callTrace base s) (p : Addr) (n : Nat) (data : event.2 = some (p, n)) :
    ∀ i : Fin n, Authorized s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨index, belongs, rfl⟩ := trace_member member
  obtain ⟨available, valid, _⟩ := entry.valid
  have header : 16 ≤ (size s).toNat := valid.event.header
  have fixed : 2008 ≤ (stateSize s).toNat := valid.fixed
  have withinEvent (offset : Nat) (fit : offset + 8 ≤ (size s).toNat) (i : Fin 8) :
      Authorized s (eventAddress s + BitVec.ofNat 64 offset + BitVec.ofNat 64 i.val) :=
    .inr (.inl ⟨⟨offset + i.val, by omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩)
  have withinState (offset : Nat) (fit : offset + 8 ≤ (stateSize s).toNat) (i : Fin 8) :
      Authorized s (stateAddress s + BitVec.ofNat 64 offset + BitVec.ofNat 64 i.val) :=
    .inl ⟨⟨offset + i.val, by omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩
  have withinQueue (tag : kind s = 24) (offset : Nat) (bound : offset + 8 ≤ 24) (i : Fin 8) :
      Authorized s (quicAddress s + BitVec.ofNat 64 offset + BitVec.ofNat 64 i.val) := by
    have layout := valid.quic (show (input s).kind = 24 by simp [input, tag])
    have fit := layout.reads_fit.2
    change (quicOffset s).toNat + 24 ≤ (stateSize s).toNat at fit
    simpa [quicAddress, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.add_assoc] using
      withinState ((quicOffset s).toNat + offset) (by omega) i
  dsimp [traceAt] at data
  split at data
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact withinEvent 8 header
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    simpa using withinEvent 0 (by omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact withinState 1504 (by omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    rename_i atSix
    have tag := (pathFacts (kind s)).2.2.1 _ belongs (.inl atSix)
    simpa using withinQueue tag 0 (by decide)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    rename_i atEight
    have tag := (pathFacts (kind s)).2.2.1 _ belongs (.inr atEight)
    exact withinQueue tag 16 (by decide)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    rename_i atFifteen
    have tag := (pathFacts (kind s)).2.2.2 (atFifteen ▸ belongs)
    have fits := (valid.event.received (show (input s).kind = 4 by simp [input, tag])).1
    change 32 + (count s).toNat ≤ (size s).toNat at fits
    exact withinEvent 24 (by omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact withinState 1336 (by omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact fun i => .inr (.inr ⟨i, rfl⟩)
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
      exact (permit w member).2 (.inr (.inl (.inr (.inr ⟨i, neq.symm⟩))))
  · intro base s t se te a b _ tag out queue
    obtain ⟨sf, sr, _⟩ := executes base s se
    obtain ⟨tf, tr, _⟩ := executes base t te
    refine ⟨sf, tf, sr, tr, ?_⟩
    have same : ∀ i ∈ path (kind s), traceAt base (stateAddress s) (eventAddress s)
        (quicAddress s) (outputAddress s) i = traceAt base (stateAddress t) (eventAddress t)
        (quicAddress t) (outputAddress t) i := by
      intro i member
      have queues := (pathFacts (kind s)).2.2.1 i member
      have as' : stateAddress s = stateAddress t := a
      have bs' : eventAddress s = eventAddress t := b
      simp only [traceAt, as', bs', out]
      split <;> try rfl
      · rw [queue (queues (.inl rfl))]
      · rw [queue (queues (.inr rfl))]
    unfold callTrace
    rw [← tag]
    exact List.map_congr_left same
  · intro base s entry
    obtain ⟨final, run, mem, status, _, _, _, keep, _⟩ := executes base s entry
    exact ⟨final, run, mem, status, keep, tracePreserved keep⟩
  · intro base s entry
    obtain ⟨final, run, _⟩ := executes base s entry
    exact ⟨final, run, lengthTrace base s⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, _, keep, _⟩ := executes base s entry
    exact ⟨final, run, tracePreserved keep, keep⟩

end Libp2p.EventRoom.ARM64
