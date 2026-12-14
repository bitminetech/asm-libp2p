import Requirements.DecayARM64Equal
import Proofs.DecayARM64
import Proofs.DecayARM64Concurrency

namespace Libp2p.Decay.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (applyStateWrites patchState read64_after_write64 write8_perm write64_outside)

private theorem lengthTrace (base : Addr) (s : State) :
    (callTrace base s).length =
      if below (armProduct (counter s) (factor s)) (threshold s) then 11 else 10 := by
  cases h : below (armProduct (counter s) (factor s)) (threshold s) <;> simp [callTrace, path, h]

private theorem trace_member {base s event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin 11, event = eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, eq.symm⟩
  cases h : below (armProduct (counter s) (factor s)) (threshold s) <;> simp [path, h] at belongs <;> omega

private theorem eventAuthorized (base : Addr) (s : State) (event : Access)
    (member : event ∈ callTrace base s) (p : Addr) (n : Nat) (data : event.2 = some (p, n)) :
    ∀ i : Fin n, Authorized s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨index, rfl⟩ := trace_member member
  dsimp [eventAt] at data
  split at data
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    intro i
    exact .inl ⟨i, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    intro i
    exact .inl ⟨i, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    intro i
    exact .inr (.inl ⟨i, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    intro i
    exact .inr (.inr ⟨i, rfl⟩)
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

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨final, run, result, _, _, _, _, mem, _, _, _⟩ := executes base s entry
    exact ⟨final, run, result, mem, by rw [mem]; exact read64_after_write64 _ _ _⟩
  · intro base s entry
    obtain ⟨final, run, _, pc, sp, status, _, _, _, gpr, vector⟩ := executes base s entry
    exact ⟨final, run, pc, sp, status, gpr, vector⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, _, mem, _, _, _⟩ := executes base s entry
    refine ⟨final, run, ?_, ?_, eventAuthorized base s⟩
    · intro a outside
      rw [mem]
      exact write64_outside _ _ _ _ (fun i hit => outside ⟨i, hit⟩)
    · intro a
      rw [mem]
      simp only [referenceMemory, Memory.write64, write8_perm]
  · intro base s entry
    obtain ⟨final, run, _, pc, _, _, _, _, _, _, _⟩ := executes base s entry
    refine ⟨final, run, pc, fun other actual => retirement_deterministic base actual run, ?_, ?_⟩
    · intro event member
      obtain ⟨i, rfl⟩ := trace_member member
      exact (entry.returnOutside i).symm
    · rw [lengthTrace]
      split <;> decide
  · intro base s entry slots size permit
    obtain ⟨final, run, _, _, _, _, _, mem, _, _, _⟩ := executes base s entry
    refine ⟨final, run, mem, retires_schedule run slots size ?_ ?_, ?_⟩
    · intro w member event part j
      obtain ⟨i, rfl⟩ := trace_member part
      intro bad
      apply (permit w member).2
      left
      exact ⟨⟨4 * i.val + j.val, by omega⟩, by
        simpa [eventAt, BitVec.ofNat_add, BitVec.add_assoc] using bad.symm⟩
    · intro w member event part p n known j neq
      have authorized := eventAuthorized base s event part p n known j
      rw [neq] at authorized
      exact (permit w member).2 (.inr authorized)
    · intro i
      dsimp only
      rw [patches_preserve, mem]
      intro w member neq
      exact (permit w member).2 (.inr (.inl ⟨i, neq.symm⟩))
  · intro base s t se te addr0 addr1 addr2 _ val0 val1 val2
    obtain ⟨sf, sr, _⟩ := executes base s se
    obtain ⟨tf, tr, _⟩ := executes base t te
    exact ⟨sf, tf, sr, tr, by simp only [callTrace, path, addr0, addr1, addr2, val0, val1, val2]⟩
  · intro base s entry
    obtain ⟨final, run, result, _, _, _, trace, mem, flags, _, _⟩ := executes base s entry
    exact ⟨final, run, mem, result, flags, trace⟩
  · intro base s entry
    obtain ⟨final, run, _⟩ := executes base s entry
    exact ⟨final, run, lengthTrace base s⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, trace, _, flags, _, _⟩ := executes base s entry
    exact ⟨final, run, trace, flags⟩

end Libp2p.Decay.ARM64
