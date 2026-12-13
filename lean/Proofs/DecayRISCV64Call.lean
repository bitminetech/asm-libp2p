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
      beforeWrite.mem = initial.mem ∧
      TailResult c p beforeWrite final (t.read (.Regidx 5)) ((t.read (.Regidx 17)).setWidth 5) := by
  obtain ⟨afterLoad, loads, prefixLoads, loadLen, loadMemory, keptLoads, loadView, romLoads, pcLoads⟩ :=
    loads_prefix entry view reader
  obtain ⟨beforeWrite, middle, prefixMiddle, middleLen, keptPointer, midMemory, midView,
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
  obtain ⟨tail, final, tailRun, tailLen, result⟩ := tail_closed entry stable rom pc pointer midView
  refine ⟨loads ++ middle ++ tail, beforeWrite, final, ?_, ?_, midMemory.trans loadMemory, result⟩
  · simpa only [List.append_assoc] using prefixLoads.follow (prefixMiddle.follow tailRun)
  · simp only [List.length_append, loadLen, middleLen, tailLen]
    omega

theorem call_numeric_refines {c : Call} {p : Placement} {initial : Machine} {s : ScalarState}
    (entry : Entry c p initial) (view : RegisterView initial s)
    (reader : ∀ a, s.readWord a = mappedBytes (p.view initial) a 8) :
    let result := canonical (mappedBytes (p.view initial) c.counter 8)
      (mappedBytes (p.view initial) c.factor 8) (mappedBytes (p.view initial) c.threshold 8)
    ∃ events beforeWrite final, Closed c p initial events final ∧
      beforeWrite.mem = initial.mem ∧ TailResult c p beforeWrite final result.1 (raisedFlags result.2) := by
  let loaded := ((s.write (.Regidx 5) (s.readWord c.counter)).write (.Regidx 6) (s.readWord c.factor)).write
    (.Regidx 12) (s.readWord c.threshold)
  have a : loaded.read (.Regidx 5) = s.readWord c.counter := rfl
  have b : loaded.read (.Regidx 6) = s.readWord c.factor := rfl
  have t : loaded.read (.Regidx 12) = s.readWord c.threshold := rfl
  obtain ⟨_, _, scratch, run, value, flags⟩ := numeric_from_loaded_words loaded
  obtain ⟨events, beforeWrite, final, closed, _, mem, output⟩ := scalarCall_refines entry view reader run
  change scratch.read (.Regidx 5) =
    (canonical (loaded.read (.Regidx 5)) (loaded.read (.Regidx 6)) (loaded.read (.Regidx 12))).1 at value
  change (scratch.read (.Regidx 17)).setWidth 5 =
    raisedFlags (canonical (loaded.read (.Regidx 5)) (loaded.read (.Regidx 6)) (loaded.read (.Regidx 12))).2 at flags
  rw [a, b, t, reader, reader, reader] at value flags
  rw [value, flags] at output
  exact ⟨events, beforeWrite, final, closed, mem, output⟩

end Libp2p.Decay.RISCV64
