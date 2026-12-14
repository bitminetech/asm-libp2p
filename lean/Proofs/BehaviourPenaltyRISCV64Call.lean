import Proofs.BehaviourPenaltyRISCV64Middle
import Proofs.BehaviourPenaltyRISCV64Tail

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem scalarCall_refines {c : Call} {p : Placement} {initial : Machine} {s t : ScalarState}
    (entry : Entry c p initial) (view : RegisterView initial s)
    (reader : ∀ a, s.readWord a = mappedBytes (p.view initial) a 8)
    {fuel : Nat} {path : List Nat}
    (numeric : runUntil 332 fuel 4
      ((s.write (.Regidx 11) (s.readWord c.count)).write (.Regidx 13) (s.readWord c.counter)) = some (path, t)) :
    ∃ events beforeWrite final, Closed c p initial events final ∧ events.map TraceEvent.pc = ([0, 2] ++ path ++ [332, 336, 338, 340]).map (addressAt c.base) ∧
      beforeWrite.mem = initial.mem ∧ KeepsControl initial beforeWrite ∧
      TailResult c p beforeWrite final (t.read (.Regidx 13)) ((t.read (.Regidx 12)).setWidth 5) ∧
      Stable p initial final ∧ byteTraffic events = bufferTraffic c ∧
      events = expectedTrace c ([0,2] ++ path ++ [332,336,338,340]) := by
  obtain ⟨afterLoad, loads, prefixLoads, loadLen, loadMemory, keptLoads, loadView, romLoads, pcLoads, controlLoads, trafficLoads, traceLoads⟩ :=
    loads_prefix entry view reader
  obtain ⟨beforeWrite, middle, prefixMiddle, middleLen, keptPointer, midMemory, midView,
    stable, rom, pc, controlMiddle, trafficMiddle, traceMiddle⟩ := middlePrefix entry keptLoads romLoads (by decide) (by decide) pcLoads loadView numeric
  have pointer : beforeWrite.regs.get? .x10 = some c.counter := by
    have readFinal := midView (.Regidx 10)
    have readInitial := view (.Regidx 10)
    change (beforeWrite.regs.get? .x10).map (fun x : Word => x) = _ at readFinal
    change (initial.regs.get? .x10).map (fun x : Word => x) = _ at readInitial
    rw [entry.counterArg] at readInitial
    change some c.counter = some (s.read (.Regidx 10)) at readInitial
    have same : ((s.write (.Regidx 11) (s.readWord c.count)).write (.Regidx 13)
        (s.readWord c.counter)).read (.Regidx 10) = s.read (.Regidx 10) := rfl
    rw [keptPointer, same, ← Option.some.inj readInitial] at readFinal
    simpa using readFinal
  obtain ⟨tail, final, tailRun, tailLen, result, finalStable, trafficTail, traceTail⟩ := tail_closed entry stable rom pc pointer midView
  refine ⟨loads ++ middle ++ tail, beforeWrite, final, ?_, ?_, midMemory.trans loadMemory, controlLoads.trans controlMiddle, result, finalStable, ?_, ?_⟩
  · simpa only [List.append_assoc] using prefixLoads.follow (prefixMiddle.follow tailRun)
  · simp only [List.map_append, loadLen, middleLen, tailLen]
    change [c.base, addressAt c.base 2] ++ _ = [c.base + 0#64, addressAt c.base 2] ++ _
    rw [BitVec.add_zero]
    rfl
  · unfold byteTraffic at trafficLoads trafficMiddle trafficTail ⊢
    rw [List.filterMap_append, List.filterMap_append, trafficLoads, trafficMiddle, trafficTail]
    rfl
  · rw [traceLoads, traceMiddle, traceTail]
    unfold expectedTrace
    rw [List.filterMap_append, List.filterMap_append]

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.scalarCall_refines
