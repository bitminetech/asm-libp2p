import Proofs.DecayRISCV64Middle
import Proofs.DecayRISCV64Tail
import Proofs.DecayRISCV64Nonzero

namespace Libp2p.Decay.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem scalarCall_refines {c : Call} {p : Placement} {initial : Machine} {s t : ScalarState}
    (entry : Entry c p initial) (view : RegisterView initial s)
    (reader : ∀ a, s.readWord a = mappedBytes (p.view initial) a 8)
    {fuel : Nat} {path : List Nat}
    (numeric : runUntil sites 546 fuel 10
      (((s.write (.Regidx 5) (s.readWord c.counter)).write (.Regidx 6) (s.readWord c.factor)).write
        (.Regidx 12) (s.readWord c.threshold)) = some (path, t)) :
    ∃ events beforeWrite final, Closed c p initial events final ∧ events.length = path.length + 7 ∧
      events = observations c ([0,4,8] ++ path ++ [546,550,554,556]) ∧
      beforeWrite.mem = initial.mem ∧ FPControlKept initial beforeWrite ∧ Stable p initial final ∧
      TailResult c p beforeWrite final (t.read (.Regidx 5)) ((t.read (.Regidx 17)).setWidth 5) := by
  obtain ⟨afterLoad, loads, prefixLoads, loadLen, loadTrace, loadMemory, loadFP, keptLoads, loadView, romLoads, pcLoads⟩ :=
    loads_prefix entry view reader
  obtain ⟨beforeWrite, middle, prefixMiddle, middleLen, middleTrace, keptPointer, midMemory, midFP, midView,
    stable, rom, pc⟩ := middlePrefix entry keptLoads romLoads (by decide) (by decide) pcLoads loadView numeric
  have pointer : beforeWrite.regs.get? .x10 = some c.counter := by
    have readFinal := midView (.Regidx 10)
    have readInitial := view (.Regidx 10)
    change (beforeWrite.regs.get? .x10).map (fun x : Word => x) = _ at readFinal
    change (initial.regs.get? .x10).map (fun x : Word => x) = _ at readInitial
    rw [entry.counterArg] at readInitial
    change some c.counter = some (s.read (.Regidx 10)) at readInitial
    have same : (((s.write (.Regidx 5) (s.readWord c.counter)).write (.Regidx 6) (s.readWord c.factor)).write
          (.Regidx 12) (s.readWord c.threshold)).read (.Regidx 10) = s.read (.Regidx 10) := rfl
    rw [keptPointer, same, ← Option.some.inj readInitial] at readFinal
    simpa using readFinal
  obtain ⟨tail, final, tailRun, tailLen, tailTrace, finalStable, result⟩ := tail_closed entry stable rom pc pointer midView
  refine ⟨loads ++ middle ++ tail, beforeWrite, final, ?_, ?_, ?_, midMemory.trans loadMemory, loadFP.trans midFP, finalStable, result⟩
  · simpa only [List.append_assoc] using prefixLoads.follow (prefixMiddle.follow tailRun)
  · simp only [List.length_append, loadLen, middleLen, tailLen]
    omega
  · rw [loadTrace, middleTrace, tailTrace]
    simp only [observations, List.filterMap_append]

theorem call_numeric_refines {c : Call} {p : Placement} {initial : Machine} {s : ScalarState}
    (entry : Entry c p initial) (view : RegisterView initial s)
    (reader : ∀ a, s.readWord a = mappedBytes (p.view initial) a 8) :
    let result := canonical (mappedBytes (p.view initial) c.counter 8)
      (mappedBytes (p.view initial) c.factor 8) (mappedBytes (p.view initial) c.threshold 8)
    ∃ events beforeWrite final, Closed c p initial events final ∧ events = callTrace c p initial ∧
      events.length ≤ 130 ∧ (callTrace c p initial).length =
        ((runUntil sites 546 123 10 (loaded c p initial)).map (fun result => result.1.length)).getD 0 + 7 ∧ beforeWrite.mem = initial.mem ∧ FPControlKept initial beforeWrite ∧ Stable p initial final ∧ TailResult c p beforeWrite final result.1 (raisedFlags result.2) := by
  let actual := ((s.write (.Regidx 5) (s.readWord c.counter)).write (.Regidx 6) (s.readWord c.factor)).write
    (.Regidx 12) (s.readWord c.threshold)
  have a : actual.read (.Regidx 5) = s.readWord c.counter := rfl
  have b : actual.read (.Regidx 6) = s.readWord c.factor := rfl
  have t : actual.read (.Regidx 12) = s.readWord c.threshold := rfl
  obtain ⟨_, path, scratch, run, value, flags⟩ := numeric_from_loaded_words actual
  obtain ⟨events, beforeWrite, final, closed, length, trace, mem, fp, kept, output⟩ := scalarCall_refines entry view reader run
  change scratch.read (.Regidx 5) =
    (canonical (actual.read (.Regidx 5)) (actual.read (.Regidx 6)) (actual.read (.Regidx 12))).1 at value
  change (scratch.read (.Regidx 17)).setWidth 5 =
    raisedFlags (canonical (actual.read (.Regidx 5)) (actual.read (.Regidx 6)) (actual.read (.Regidx 12))).2 at flags
  rw [a, b, t, reader, reader, reader] at value flags
  rw [value, flags] at output
  have bounded := middle_budget run
  have exactBudget := runUntil_budget run (budget := 123) bounded
  have publicRun := public_path (t := loaded c p initial)
    (a.trans (reader c.counter)) (b.trans (reader c.factor)) (t.trans (reader c.threshold)) exactBudget
  obtain ⟨publicFinal, publicRun⟩ := publicRun
  refine ⟨events, beforeWrite, final, closed, ?_, by omega, ?_, mem, fp, kept, output⟩
  · rw [trace, callTrace, publicRun]
    rfl
  · rw [publicRun]
    change (callTrace c p initial).length = path.length + 7
    have eq : events = callTrace c p initial := by rw [trace, callTrace, publicRun]; rfl
    rwa [← eq]

theorem run_entry {c : Call} {p : Placement} {initial : Machine} (entry : Entry c p initial) :
    let result := reference c p initial
    ∃ beforeWrite final, Closed c p initial (callTrace c p initial) final ∧
      (callTrace c p initial).length ≤ 130 ∧ (callTrace c p initial).length =
        ((runUntil sites 546 123 10 (loaded c p initial)).map (fun result => result.1.length)).getD 0 + 7 ∧ beforeWrite.mem = initial.mem ∧
      FPControlKept initial beforeWrite ∧ Stable p initial final ∧
      TailResult c p beforeWrite final result.1 (raisedFlags result.2) := by
  let scalar : ScalarState :=
    { regs := fun r => (projectReg initial r).getD 0
      readWord := fun a => mappedBytes (p.view initial) a 8 }
  have view : RegisterView initial scalar := by
    intro r
    have has := entry.registerFile r
    cases eq : projectReg initial r with
    | none => simp [eq] at has
    | some value =>
      change some value = some (if r == LeanRV64D.Functions.zreg then 0 else (projectReg initial r).getD 0)
      split
      · rename_i zero
        cases r with
        | Regidx i =>
          change (i == 0#5) = true at zero
          rw [beq_iff_eq.mp zero] at eq
          exact eq.symm
      · rw [eq]
        rfl
  obtain ⟨events, beforeWrite, final, live, rfl, bound, timing, mem, fp, frame, tail⟩ :=
    call_numeric_refines entry view (fun _ => rfl)
  exact ⟨beforeWrite, final, live, bound, timing, mem, fp, frame, tail⟩

end Libp2p.Decay.RISCV64
