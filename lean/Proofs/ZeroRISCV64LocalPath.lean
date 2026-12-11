import Proofs.ZeroRISCV64LocalScalar
import Proofs.ZeroRISCV64Trace

namespace Libp2p.Zero.RISCV64

open Libp2p.Copy.RISCV64 (DataAccess)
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

structure LocalAccess (p : Placement) (base : Address) (inputs : List Region) (output : Region)
    (indices : List Index) (accesses : List DataAccess) (s t : Machine) : Prop where
  path : LocalRun p base inputs output indices s t
  trace : RunAccess base indices accesses s t

theorem LocalAccess.single {p : Placement} {base : Address} {inputs : List Region} {output : Region}
    {i : Index} {accesses : List DataAccess} {s t : Machine}
    (one : LocalAt p base inputs output i s t) (access : accessAt s i = accesses) :
    LocalAccess p base inputs output [i] accesses s t :=
  ⟨.single one, .single one.1 access⟩

theorem LocalAccess.append {p : Placement} {base : Address} {inputs : List Region} {output : Region}
    {xs ys : List Index} {one two : List DataAccess} {s t u : Machine}
    (left : LocalAccess p base inputs output xs one s t) (right : LocalAccess p base inputs output ys two t u) :
    LocalAccess p base inputs output (xs ++ ys) (one ++ two) s u :=
  ⟨left.path.append right.path, left.trace.append right.trace⟩

theorem LocalRun.accessFree {p : Placement} {base : Address} {inputs : List Region} {output : Region}
    {indices : List Index} {s t : Machine} (walk : LocalRun p base inputs output indices s t)
    (free : ∀ i ∈ indices, AccessFree i) : LocalAccess p base inputs output indices [] s t :=
  ⟨walk, walk.run.accessFree free⟩

end Libp2p.Zero.RISCV64
