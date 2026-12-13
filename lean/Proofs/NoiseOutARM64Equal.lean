import Requirements.NoiseOutARM64Equal
import Proofs.NoiseOutARM64
import Proofs.NoiseOutARM64Concurrency

namespace Libp2p.NoiseOut.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm write64_outside)

private theorem executes (base : Word) (s : State) (entry : Entry base s) :
    ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
      final.readReg64 .x0 = expectedStatus s ∧ final.mem = expectedMemory s ∧
      final.sp = s.sp ∧ final.status = .Running ∧ ambient final = ambient s ∧
      ∀ i : BitVec 5, i ∉ [0#5, 3#5, 4#5, 5#5] → final.regs.read i = s.regs.read i := by
  obtain ⟨final, trace, rest⟩ := actualRoute base s entry
  exact ⟨final, trace.trace, rest⟩

private theorem siteRange (s : State) {site : Nat} (member : site ∈ path s) : site < 17 := by
  cases ok : fits s <;> cases t : transport s <;>
    simp [path, ok, t] at member <;> omega

private theorem codeOwned {base : Word} {s : State} {event : Access}
    (member : event ∈ callTrace base s) (j : Fin 4) :
    Protected base s (event.1 + BitVec.ofNat 64 j.val) := by
  obtain ⟨i, within, rfl⟩ := List.mem_map.mp member
  have small := siteRange s within
  exact .inl ⟨⟨4*i + j.val, by omega⟩, by
    simp [eventAt, BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem dataOwned {base : Word} {s : State} {event : Access}
    (member : event ∈ callTrace base s) (write : Bool) (p : Word) (n : Nat)
    (observed : event.2 = some (write, p, n)) (j : Fin n) :
    Protected base s (p + BitVec.ofNat 64 j.val) := by
  obtain ⟨i, within, rfl⟩ := List.mem_map.mp member
  have inConn (off : Nat) (fit : off + 8 ≤ connectionExtent) (k : Fin 8) :
      span (s.readReg64 .x0) connectionExtent (s.readReg64 .x0 + BitVec.ofNat 64 off + BitVec.ofNat 64 k.val) :=
    ⟨⟨off + k.val, by omega⟩, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
  simp only [eventAt] at observed
  split at observed
  · obtain ⟨_, rest⟩ := Prod.mk.inj (Option.some.inj observed)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact .inr (.inl (inConn 152 (by decide) j))
  · obtain ⟨_, rest⟩ := Prod.mk.inj (Option.some.inj observed)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact .inr (.inr (.inl ⟨j, rfl⟩))
  · obtain ⟨_, rest⟩ := Prod.mk.inj (Option.some.inj observed)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact .inr (.inl (inConn 152 (by decide) j))
  · obtain ⟨_, rest⟩ := Prod.mk.inj (Option.some.inj observed)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact .inr (.inl (inConn 8 (by decide) j))
  · obtain ⟨_, rest⟩ := Prod.mk.inj (Option.some.inj observed)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact .inr (.inl (inConn 1624 (by decide) j))
  · obtain ⟨_, rest⟩ := Prod.mk.inj (Option.some.inj observed)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact .inr (.inr (.inr (.inl ⟨j, rfl⟩)))
  · contradiction

private theorem patches_preserve (s : State) (writes : List (Word × BitVec 8)) (address : Word)
    (away : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.cells address = s.mem.cells address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells address = _
    rw [ih _ (fun z member => away z (List.mem_cons_of_mem _ member))]
    change (s.mem.write8 w.1 w.2).cells address = _
    simp [Memory.write8, away w List.mem_cons_self]

section
attribute [local irreducible] Program.evalInst program

private theorem observed_deterministic (base : Word) {s l r : State} {i j : Access}
    (left : ObservedStep (program base) s l i) (right : ObservedStep (program base) s r j) :
    l = r := by
  cases left with
  | @exec leftInst _ leftFetch _ _ =>
    cases right with
    | @exec rightInst _ rightFetch _ _ =>
      have same := Option.some.inj (leftFetch.symm.trans rightFetch)
      rw [same]

private theorem retirement_deterministic (base : Word) {s l r : State} {events : List Access}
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

private theorem steps (base : Word) (s : State) :
    (callTrace base s).length = (if fits s then if transport s then 14 else 15 else 8) := by
  cases ok : fits s <;> cases t : transport s <;> simp [callTrace, path, ok, t]

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨final, run, _, status, mem, _⟩ := executes base s entry
    refine ⟨final, run, status, mem, ?_, ?_⟩
    · intro no
      rw [mem, (expected_on_shortage s entry.valid no).2]
    · intro yes
      rw [mem, (expected_on_success s entry.valid yes).2]
      exact read64_after_write64 _ _ _
  · intro base s entry
    obtain ⟨final, run, pc, _, _, sp, live, keep, regs⟩ := executes base s entry
    exact ⟨final, run, pc, sp, live.trans entry.running.symm, regs, keep⟩
  · intro base s entry
    obtain ⟨final, run, _, _, mem, _⟩ := executes base s entry
    refine ⟨final, run, ?_, ?_, fun e member => dataOwned member⟩
    · intro addr outside
      rw [mem]
      cases fit : fits s
      · rw [(expected_on_shortage s entry.valid fit).2]
      · rw [(expected_on_success s entry.valid fit).2, write64_outside]
        · cases t : transport s
          · simp only [Bool.false_eq_true, if_false]
            rw [write64_outside, write64_outside]
            · exact fun i hit => outside (.inl ⟨i, hit⟩)
            · exact fun i hit => outside (.inr (.inl ⟨i, hit⟩))
          · simp only [if_true]
            exact write64_outside _ _ _ _ (fun i hit => outside (.inl ⟨i, hit⟩))
        · exact fun i hit => outside (.inr (.inr ⟨i, hit⟩))
    · intro addr
      rw [mem]
      cases fit : fits s
      · rw [(expected_on_shortage s entry.valid fit).2]
      · rw [(expected_on_success s entry.valid fit).2]
        cases t : transport s <;> simp only [if_true, if_false, Bool.false_eq_true, Memory.write64, write8_perm]
  · intro base s entry
    obtain ⟨final, run, pc, _⟩ := executes base s entry
    refine ⟨final, run, pc, fun other trace => retirement_deterministic base trace run, ?_, ?_⟩
    · intro event mem
      obtain ⟨i, within, rfl⟩ := List.mem_map.mp mem
      exact (entry.returnOutside ⟨i, siteRange s within⟩).symm
    · rw [steps]
      cases fits s <;> cases transport s <;> decide
  · intro base s entry slots length permit
    obtain ⟨final, run, _, _, mem, _⟩ := executes base s entry
    have apart : ∀ w ∈ slots.flatten, ¬ Protected base s w.1 := fun w belongs => (permit w belongs).2
    refine ⟨final, run, mem, retires_schedule run slots length apart ?_ ?_, ?_⟩
    · intro e inside j
      exact codeOwned inside j
    · intro e inside wr p n event j
      exact dataOwned inside wr p n event j
    · intro addr inside
      rw [patches_preserve, mem]
      intro w member eq
      exact apart w member (eq ▸ inside)
  · intro base s t se te a b c _ usedEq wantedEq transportEq
    obtain ⟨sf, sr, _⟩ := executes base s se
    obtain ⟨tf, tr, _⟩ := executes base t te
    have pathEq : path s = path t := by
      simp [path, fits, wantedEq, usedEq, transportEq]
    refine ⟨sf, tf, sr, tr, ?_⟩
    unfold callTrace
    rw [pathEq]
    apply List.map_congr_left
    intro i member
    simp only [eventAt, a, b, c]
  · intro base s entry
    obtain ⟨final, run, _, status, mem, _, _, keep, _⟩ := executes base s entry
    exact ⟨final, run, mem, status, keep, tracePreserved keep⟩
  · intro base s entry
    obtain ⟨final, run, _⟩ := executes base s entry
    exact ⟨final, run, steps base s⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, _, keep, _⟩ := executes base s entry
    exact ⟨final, run, tracePreserved keep, keep⟩

end Libp2p.NoiseOut.ARM64
