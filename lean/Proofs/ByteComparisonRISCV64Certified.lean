import Proofs.ByteComparisonRISCV64Entry

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D
open Discv5.Baseline
open Libp2p.Copy.RISCV64 (Event applyPeers applyPeers_regs applyPeers_append)

def protectedRegions (job sp out : Address) (inputs : List Region) : List Region :=
  ⟨job, 48⟩ :: writeRegions sp out ++ inputs

inductive Certified (p : Placement) (base job left right out sp ra : Address) (inputs : List Region) :
    List Event → Machine → Machine → Prop where
  | done {s : Machine} (returned : s.regs.get? .PC = some ra) :
      Certified p base job left right out sp ra inputs [] s s
  | next {i : Index} {tail : List Event} {s t u : Machine}
      (outside : sitePC base i ≠ ra) (one : LocalAt p base (protectedRegions job sp out inputs) i s t)
      (rest : Certified p base job left right out sp ra inputs tail t u) :
      Certified p base job left right out sp ra inputs (observation base i s :: tail) s u
  | called {tail : List Event} {s t u v : Machine}
      (outsideWrapper : sitePC base 20 ≠ ra)
      (outsideLeaf : ∀ i : ByteEquality.RISCV64.Index, ByteEquality.RISCV64.sitePC (callee base) i ≠ ra)
      (one : LocalAt p base (protectedRegions job sp out inputs) 20 s t)
      (leaf : ByteEquality.RISCV64.Serial p (callee base) job left right out (sequentialTarget base 20) t u)
      (closed : ByteEquality.RISCV64.ClosedRun p (callee base) (sequentialTarget base 20) inputs ⟨out, 8⟩
        (ByteEquality.RISCV64.callSites (ByteEquality.RISCV64.readJob p t job))
        (ByteEquality.RISCV64.callEvents (callee base) job left right out (ByteEquality.RISCV64.readJob p t job))
        t u)
      (rest : Certified p base job left right out sp ra inputs tail u v) :
      Certified p base job left right out sp ra inputs (observation base 20 s ::
        (ByteEquality.RISCV64.callEvents (callee base) job left right out
          (ByteEquality.RISCV64.readJob p t job) ++ tail)) s v

theorem Certified.observed {p base job left right out sp ra inputs events s t}
    (run : Certified p base job left right out sp ra inputs events s t) :
    Observed p base job left right out ra events s t := by
  induction run with
  | done returned => exact .done returned
  | next outside one _ ih => exact .next outside one.fetched ih
  | called outside leafOutside one leaf _ _ ih =>
    exact .called outside leafOutside one.fetched leaf ih

theorem LocalPath.prependCertified {p base job left right out sp ra inputs indices head tail s t u}
    (outside : ∀ i : Index, sitePC base i ≠ ra)
    (prefixPath : LocalPath p base (protectedRegions job sp out inputs) indices head s t)
    (suffixPath : Certified p base job left right out sp ra inputs tail t u) :
    Certified p base job left right out sp ra inputs (head ++ tail) s u := by
  induction prefixPath with
  | done => exact suffixPath
  | step one _ ih => exact .next (outside _) one (ih suffixPath)

theorem SafeBatch.forLeaf {p base job sp out inputs peers}
    (safe : SafeBatch p base (protectedRegions job sp out inputs) peers) :
    ByteEquality.RISCV64.SafeBatch p (callee base) inputs ⟨out, 8⟩ peers := by
  intro peer member
  have one := safe peer member
  refine ⟨one.ordinary, one.leafCode, ?_, ?_⟩
  · intro r hr x within
    exact one.data r (by simp [protectedRegions, writeRegions, hr]) x within
  · intro x within
    exact one.data _ (by simp [protectedRegions, writeRegions]) x within

end Libp2p.ByteComparison.RISCV64
