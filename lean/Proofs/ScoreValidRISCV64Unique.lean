import Proofs.ScoreDeliveryRISCV64Equal
import Proofs.HeapFreeRISCV64Unique
import Models.ScoreValidRISCV64Contract

noncomputable section
namespace Libp2p.ScoreValid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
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




theorem loopUnique {c : Call} {a : Word} {xs : List Delivery} {x t u : Machine} {p : Mapping}
    {es fs : List Trace} (h : Loop c p a xs x es t) (g : Loop c p a xs x fs u) : es = fs ∧ t = u := by
  induction xs generalizing a x es fs with
  | nil =>
    rw [Loop] at h g
    exact ⟨h.1.trans g.1.symm,segment_unique h.2 g.2 rfl⟩
  | cons d ds ih =>
    rw [Loop] at h g
    obtain ⟨v,y,z,i,hp,j,rfl,f,k,l,m⟩ := h
    obtain ⟨v',y',z',i',hp',j',rfl,f',k',l',m'⟩ := g
    cases segment_unique f f' rfl
    obtain ⟨rfl,rfl,rfl⟩ := ScoreDelivery.RISCV64.unique k k'
    cases segment_unique l l' rfl
    obtain ⟨rfl,rfl⟩ := ih m m'
    exact ⟨rfl,rfl⟩

theorem unique {c : Call} {p : Mapping} {s t u : Machine} {es fs : List Trace}
    (h : Run c p s es t) (g : Run c p s fs u) : es = fs ∧ t = u := by
  obtain ⟨a,b,f,k,l⟩ := h
  obtain ⟨a',b',f',k',l'⟩ := g
  cases segment_unique f f' rfl
  cases segment_unique k k' rfl
  exact loopUnique l l'

end Libp2p.ScoreValid.RISCV64
