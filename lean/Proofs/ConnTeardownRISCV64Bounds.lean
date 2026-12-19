import Requirements.ConnTeardownRISCV64Equal
import Proofs.ConnTeardownRISCV64Public
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false



theorem localTiming : sites.all (fun s => timingSafe s.scalar) = true := by
  decide +kernel

theorem prepareBound (c : Call) (r : StreamKill.Request) :
    (prepareEvents c r ++ killCallEvents c).length + (againEvents c).length ≤ 96 := by
  by_cases last : r.free.next = -1 <;> by_cases kind : r.kind - 1 < 2 <;> by_cases missing : r.free.peer = -1 <;>
    simp only [prepareEvents,prefixEvents,nextEvents,gossipEvents,optionalEvents,rowEvents,last,kind,missing,if_true,if_false,List.length_append] <;>
    exact Nat.le_of_ble_eq_true rfl

theorem loopBound (c : Call) (rs : List StreamKill.Request) :
    loopSteps c rs ≤ 6 + 96*rs.length := by
  induction rs with
  | nil => exact Nat.le_of_ble_eq_true rfl
  | cons r rs ih =>
    rw [loopSteps,List.length_cons,Nat.mul_succ]
    have step := prepareBound c r
    omega

theorem pathBound (c : Call) : routeSteps c ≤ 100 := by
  unfold routeSteps
  split
  · unfold flagEvents deliveryEvents
    by_cases a : c.a.q.flags &&& 1 = 0 <;> by_cases b : report c.a.q.flags = true <;>
      by_cases d : ShellEvent.Fits (reservation c.a.q) <;>
      simp only [a,b,d,if_true,if_false,List.length_append] <;> exact Nat.le_of_ble_eq_true rfl
  split
  · exact Nat.le_of_ble_eq_true rfl
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem StreamsRun.count {rs : List StreamKill.Request} {xs : RouteLog}
    (x : StreamsRun c p rs s t xs) : xs.length = rs.length := by
  induction rs generalizing s xs with
  | nil =>
    rw [StreamsRun] at x
    rw [x.2]; rfl
  | cons w ws ih =>
    rw [StreamsRun] at x
    obtain ⟨_,_,_,_,_,_,_,tail,rfl⟩ := x
    rw [List.length_cons,ih tail,List.length_cons]

theorem RouteRun.count {xs : RouteLog} (x : RouteRun c p s t xs) : xs.length ≤ 2 := by
  obtain ⟨_,_,d⟩ := x
  split at d
  · obtain ⟨opt,_,rfl⟩ := d
    cases opt <;> exact Nat.le_of_ble_eq_true rfl
  obtain ⟨_,_,f⟩ := d
  split at f
  · rw [f.2]; decide
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := f
  exact Nat.le_refl _

theorem bounded {tr : Report} (g : Geometry c.a) (run : Execution c p s tr u) : Bounded c tr := by
  obtain ⟨_,_,_,_,_,xs,ys,_⟩ := run
  refine ⟨xs.count,ys.count,?_⟩
  have path := pathBound c
  have steps := loopBound c c.a.q.streams
  have outer : (leadEvents c).length + (preFree c).length + (postFree c).length + (restoreEvents c).length ≤ 44 := by
    exact Nat.le_of_ble_eq_true rfl
  have limit := g.streams
  unfold localSteps
  omega

end Libp2p.ConnTeardown.RISCV64
