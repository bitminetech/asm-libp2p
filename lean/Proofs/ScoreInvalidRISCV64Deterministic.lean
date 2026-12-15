import Proofs.ScoreInvalidRISCV64Unique
noncomputable section
namespace Libp2p.ScoreInvalid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

namespace Counter
open Libp2p.BehaviourPenalty.RISCV64

theorem deterministic {a : BehaviourPenalty.RISCV64.Call} {s t u : Machine} {x y : TraceEvent}
    (l : ObservedStep a x s t) (r : ObservedStep a y s u) : x = y ∧ t = u := by
  obtain ⟨i,hi,si,rfl⟩ := l.linked
  obtain ⟨j,hj,sj,rfl⟩ := r.linked
  obtain ⟨⟨oi,ei,ii⟩,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨⟨oj,ej,ij⟩,_,rfl⟩ := List.mem_map.mp hj
  obtain ⟨pc,_,fetch,decode,retire⟩ := si
  obtain ⟨pc',_,fetch',decode',retire'⟩ := sj
  have enc : ei = ej := fetch_injective (EStateM.Result.ok.inj (fetch.symm.trans fetch')).1
  subst ej
  have inst : ii = ij := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
  subst ij
  refine ⟨?_,(EStateM.Result.ok.inj (retire.symm.trans retire')).2⟩
  have same : addressAt a.base oi = addressAt a.base oj := Option.some.inj (pc.symm.trans pc')
  simp only [observed,same]

theorem closed_unique {a : BehaviourPenalty.RISCV64.Call} {p : Placement}
    {s t u : Machine} {xs ys : List TraceEvent} (l : Closed a p s xs t) (r : Closed a p s ys u) :
    xs = ys ∧ t = u := by
  induction l generalizing u ys with
  | done _ returned =>
    cases r with
    | done => exact ⟨rfl,rfl⟩
    | next edge _ =>
      obtain ⟨_,_,step,_⟩ := (edge [] (by simp)).linked
      exact (step.inside returned).elim
  | next edge _ ih =>
    cases r with
    | done _ returned =>
      obtain ⟨_,_,step,_⟩ := (edge [] (by simp)).linked
      exact (step.inside returned).elim
    | next other tail =>
      obtain ⟨rfl,same⟩ := deterministic (edge [] (by simp)) (other [] (by simp))
      change _ = _ at same
      cases same
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

end Counter

theorem unique {c : Call} {p : Mapping} {s t u : Machine}
    {xs ys : List BehaviourPenalty.RISCV64.TraceEvent} (l : Run c p s xs t) (r : Run c p s ys u) :
    xs = ys ∧ t = u := by
  obtain ⟨v,a,b⟩ := l
  obtain ⟨w,d,f⟩ := r
  have eq := segment_unique a d rfl
  subst w
  by_cases h : active c.q
  · rw [if_pos h] at b f
    exact Counter.closed_unique b.retires f.retires
  · rw [if_neg h] at b f
    exact ⟨b.2.trans f.2.symm,b.1.trans f.1.symm⟩

end Libp2p.ScoreInvalid.RISCV64
