import Requirements.SeenFindRISCV64Equal
import Proofs.IdxFindRISCV64Equal

noncomputable section
namespace Libp2p.SeenFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open IdxFind (Request DataAt SameLayout)
open IdxFind.RISCV64 (Borrowed OutByte)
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

theorem unique {c : Call} {p : Mapping} {s t u : Machine}
    (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨a,b',start,cb,mid,_,stop⟩ := h
  obtain ⟨d,f,start',_,mid',_,stop'⟩ := g
  have eq := segment_unique start start' rfl
  subst d
  have term : IdxFind.RISCV64.TerminationClaim := IdxFind.RISCV64.equal.termination
  obtain ⟨_,_,_,det,_⟩ := term _ _ _ _ _ _ _ _ cb
  have eq := (det _ _ mid).1.trans (det _ _ mid').1.symm
  subst f
  exact segment_unique stop stop' rfl

end Libp2p.SeenFind.RISCV64
