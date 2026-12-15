import Proofs.HeapFreeRISCV64Unique
import Requirements.StreamResetRISCV64Equal

noncomputable section
namespace Libp2p.StreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => simp at len
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' (Nat.succ.inj len)


theorem loop_unique {c : Call} {p : Mapping} {s t u : Machine} {xs : List Node}
    (h : Loop c p xs s t) (g : Loop c p xs s u) : t = u := by
  induction xs generalizing s with
  | nil => exact segment_unique h g rfl
  | cons x xs ih =>
    rw [Loop] at h g
    obtain ⟨a,b,w,l,_,m,n,z⟩ := h
    obtain ⟨a',b',w',l',_,m',n',z'⟩ := g
    cases segment_unique l l' rfl
    cases HeapFree.RISCV64.unique m m'
    cases segment_unique n n' rfl
    exact ih z z'

theorem unique {c : Call} {p : Mapping} {s t u : Machine}
    (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨x,l,m⟩ := h
  obtain ⟨x',l',m'⟩ := g
  cases segment_unique l l' rfl
  exact loop_unique m m'

end Libp2p.StreamReset.RISCV64
