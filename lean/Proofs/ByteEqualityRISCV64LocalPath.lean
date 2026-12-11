import Proofs.ByteEqualityRISCV64LocalScalar
import Proofs.ByteEqualityRISCV64Trace

namespace Libp2p.ByteEquality.RISCV64

open Libp2p.Copy.RISCV64 (DataAccess Event)
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

inductive LocalRun (p : Placement) (base : Address) (inputs : List Region) (output : Region) :
    List Index → Machine → Machine → Prop where
  | done (s : Machine) : LocalRun p base inputs output [] s s
  | step {i : Index} {trail : List Index} {s t u : Machine} :
    LocalAt p base inputs output i s t → LocalRun p base inputs output trail t u →
    LocalRun p base inputs output (i :: trail) s u

theorem LocalRun.single {p : Placement} {base : Address} {inputs : List Region} {output : Region}
    {i : Index} {s t : Machine} (one : LocalAt p base inputs output i s t) :
    LocalRun p base inputs output [i] s t :=
  .step one (.done t)

theorem LocalRun.append {p : Placement} {base : Address} {inputs : List Region} {output : Region}
    {xs ys : List Index} {s t u : Machine} (left : LocalRun p base inputs output xs s t)
    (right : LocalRun p base inputs output ys t u) : LocalRun p base inputs output (xs ++ ys) s u := by
  induction left with
  | done => exact right
  | step one _ ih => exact .step one (ih right)

theorem LocalRun.run {p : Placement} {base : Address} {inputs : List Region} {output : Region}
    {indices : List Index} {s t : Machine} (walk : LocalRun p base inputs output indices s t) :
    Run base indices s t := by
  induction walk with
  | done => exact .done _
  | step one _ ih => exact .step one.1 ih

structure LocalLog (p : Placement) (base : Address) (inputs : List Region) (output : Region)
    (sites : List Index) (events : List Event) (s t : Machine) : Prop where
  localRun : LocalRun p base inputs output sites s t
  observed : Observed base sites events s t

theorem LocalLog.single {p : Placement} {base : Address} {inputs : List Region} {output : Region}
    {i : Index} {data : List DataAccess} {s t : Machine}
    (step : LocalAt p base inputs output i s t) (access : accessAt s i = data) :
    LocalLog p base inputs output [i] [(sitePC base i, data)] s t :=
  ⟨.single step, by rw [← access]; exact .step step.1 (.done t)⟩

theorem LocalLog.append {p : Placement} {base : Address} {inputs : List Region} {output : Region}
    {is js : List Index} {xs ys : List Event} {s t u : Machine}
    (first : LocalLog p base inputs output is xs s t)
    (second : LocalLog p base inputs output js ys t u) :
    LocalLog p base inputs output (is ++ js) (xs ++ ys) s u :=
  ⟨first.localRun.append second.localRun, first.observed.append second.observed⟩

end Libp2p.ByteEquality.RISCV64
