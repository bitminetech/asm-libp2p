import Proofs.ByteComparisonRISCV64Edges
import Proofs.ByteEqualityRISCV64Equal

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (Event DataAccess)
abbrev Placement := Discv5.RISCV64.LinuxRAM.Placement

def accessAt (s : Machine) (i : Index) : List DataAccess :=
  match (siteAt i).scalar with
  | .LOAD (offset, reg, _, _, width) =>
    match (rX_bits reg).run s with
    | .ok base _ => [⟨base + sign_extend (m := 64) offset, width, false⟩]
    | .error _ _ => []
  | .STORE (offset, _, reg, width) =>
    match (rX_bits reg).run s with
    | .ok base _ => [⟨base + sign_extend (m := 64) offset, width, true⟩]
    | .error _ _ => []
  | _ => []

def observation (base : Address) (i : Index) (s : Machine) : Event :=
  (sitePC base i, accessAt s i)

inductive Observed (p : Placement) (base job left right out target : Address) :
    List Event → Machine → Machine → Prop where
  | done {s : Machine} (atReturn : s.regs.get? .PC = some target) :
      Observed p base job left right out target [] s s
  | next {i : Index} {tail : List Event} {s t u : Machine}
      (outside : sitePC base i ≠ target) (fetched : Fetched base i s t)
      (rest : Observed p base job left right out target tail t u) :
      Observed p base job left right out target (observation base i s :: tail) s u
  | called {tail : List Event} {s t u v : Machine}
      (outsideWrapper : sitePC base 20 ≠ target)
      (outsideLeaf : ∀ i : ByteEquality.RISCV64.Index,
        ByteEquality.RISCV64.sitePC (callee base) i ≠ target)
      (fetched : Fetched base 20 s t)
      (leaf : ByteEquality.RISCV64.Serial p (callee base) job left right out
        (sequentialTarget base 20) t u)
      (rest : Observed p base job left right out target tail u v) :
      Observed p base job left right out target (observation base 20 s ::
        (ByteEquality.RISCV64.callEvents (callee base) job left right out
          (ByteEquality.RISCV64.readJob p t job) ++ tail)) s v

theorem verifiedLeaf {p : Placement} {base job left right out : Address}
    {inputs : List Region} {t : Machine}
    (entry : ByteEquality.RISCV64.Entry p (callee base) job left right out
      (sequentialTarget base 20) inputs t) :
    ∃ u, ByteEquality.RISCV64.Serial p (callee base) job left right out
        (sequentialTarget base 20) t u ∧
      ByteEquality.RISCV64.ABI (sequentialTarget base 20) t u ∧
      ByteEquality.RISCV64.Frame p ⟨out, 8⟩ t u ∧
      ByteEquality.RISCV64.Result p job left right out t u ∧
      ((ByteEquality.RISCV64.outcome p t job left right).isSome = true →
        ByteEquality.RISCV64.Cleared u) ∧
      ByteEquality.RISCV64.ClosedRun p (callee base) (sequentialTarget base 20) inputs ⟨out, 8⟩
        (ByteEquality.RISCV64.callSites (ByteEquality.RISCV64.readJob p t job))
        (ByteEquality.RISCV64.callEvents (callee base) job left right out (ByteEquality.RISCV64.readJob p t job))
        t u := by
  obtain ⟨u, run, abi, frame⟩ := ByteEquality.RISCV64.equal.effects p (callee base)
    job left right out (sequentialTarget base 20) inputs t entry
  obtain ⟨v, observed, _, result, clear⟩ := ByteEquality.RISCV64.equal.disclosure p (callee base)
    job left right out (sequentialTarget base 20) inputs t entry
  have same := (run.2.unique observed.2).2
  subst v
  obtain ⟨w, native, _, returned, _⟩ := ByteEquality.RISCV64.call entry.boundary entry.code entry.pc
    entry.link entry.even entry.jobArgument entry.leftArgument entry.rightArgument entry.outputArgument
    (ByteEquality.RISCV64.entryReads entry) (ByteEquality.RISCV64.outputSpan entry.outputFits)
    entry.outputAligned (ByteEquality.RISCV64.entryRange entry)
  have wSame := (run.2.unique native.observed).2
  subst w
  obtain ⟨log, closed, trace⟩ := native.localRun.close returned entry.outside
  have logSame := (trace.unique run.2).1
  subst log
  exact ⟨u, run, abi, frame, result, clear, closed⟩

end Libp2p.ByteComparison.RISCV64
