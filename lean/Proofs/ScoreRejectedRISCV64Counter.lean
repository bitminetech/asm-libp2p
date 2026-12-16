import Proofs.ScoreRejectedRISCV64CounterCall
import Proofs.ScoreRejectedRISCV64CounterSkip
import Proofs.BehaviourPenaltyRISCV64Numeric

noncomputable section
namespace Libp2p.BehaviourPenalty.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

private def scalarEntry (p : Placement) (s : Machine) : ScalarState :=
  { regs := fun r => (projectReg s r).getD 0, readWord := fun a => mappedBytes (p.view s) a 8 }

private theorem entryView {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    RegisterView s (scalarEntry p s) := by
  intro r
  by_cases zero : (r == zreg) = true
  · cases r with
    | Regidx i =>
      change (i == 0#5) = true at zero
      have h := beq_iff_eq.mp zero
      subst i
      rfl
  · obtain ⟨w,h⟩ := entry.gprs r
    have view : (scalarEntry p s).read r = w := by
      unfold ScalarState.read scalarEntry
      rw [if_neg zero]
      change (projectReg s r).getD 0 = w
      rw [h]
      rfl
    exact h.trans (congrArg some view.symm)

private def loaded (c : Call) (p : Placement) (s : Machine) : ScalarState :=
  let base := scalarEntry p s
  (base.write (.Regidx 11) (base.readWord c.count)).write (.Regidx 13) (base.readWord c.counter)


theorem counterFrame {c : Call} {p : Placement} {s t : Machine} {xs : List TraceEvent}
    (entry : Entry c p s) (run : Run c p s xs t) :
    ScoreInvalid.RISCV64.Initialized t ∧ RAMFrame p.ordinary s t := by
  obtain ⟨_,_,_,_,exec,_⟩ := numeric_path (loaded c p s)
  obtain ⟨_,_,u,closed,_,_,_,_,stable,⟨v,view⟩,_⟩ :=
    scalarCall_registers entry (entryView entry) (fun _ => rfl) exec
  have same := (ScoreInvalid.RISCV64.Counter.closed_unique run.retires closed).2
  subst u
  refine ⟨?_,stable.ram⟩
  have existsReg (i : BitVec 5) (ne : i ≠ 0#5) : ∃ w, t.regs.get? (physicalReg i.toNat).1 = some w := by
    have eq := view (.Regidx i)
    simp only [projectReg] at eq
    split at eq
    · contradiction
    obtain ⟨w,hw,_⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨w,hw⟩
  intro i
  by_cases z : i = 0
  · subst i; exact existsReg 31 (by decide)
  exact existsReg i z

end Libp2p.BehaviourPenalty.RISCV64

namespace Libp2p.ScoreInvalid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem frameAfter {c : Call} {p : Mapping} {s t : Machine}
    {xs : List BehaviourPenalty.RISCV64.TraceEvent}
    (entry : Boundary c p s) (run : Run c p s xs t) :
    Initialized t ∧ RAMFrame p.ordinary s t := by
  obtain ⟨v,first,tail⟩ := run
  by_cases h : active c.q
  · obtain ⟨w,second,hw⟩ := ready entry h
    cases segment_unique first second rfl
    rw [if_pos h] at tail
    obtain ⟨g,ram⟩ := BehaviourPenalty.RISCV64.counterFrame (entry.add h _ hw) tail
    exact ⟨g,hw.1.ordinary.trans ram⟩
  obtain ⟨w,second,⟨stable,_⟩,g⟩ := skipRegisters entry h
  cases segment_unique first second rfl
  rw [if_neg h] at tail
  rw [tail.1]
  exact ⟨g,stable.ordinary⟩

end Libp2p.ScoreInvalid.RISCV64
