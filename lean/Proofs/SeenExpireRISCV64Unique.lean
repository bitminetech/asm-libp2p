import Proofs.SeenDropTailRISCV64Equal
import Proofs.HeapFreeRISCV64Unique
import Models.SeenExpireRISCV64Contract

noncomputable section
namespace Libp2p.SeenExpire.RISCV64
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



theorem loopUnique {c : Call} {xs : List Row} {x t u : Machine}
    (h : Loop c xs x t) (g : Loop c xs x u) : t = u := by
  induction xs generalizing x with
  | nil =>
    rw [Loop] at h g
    obtain ⟨a,f,l⟩ := h
    obtain ⟨a',f',l'⟩ := g
    cases segment_unique f f' rfl
    exact segment_unique l l' rfl
  | cons d ds ih =>
    rw [Loop] at h g
    obtain ⟨a,w,f,k,l⟩ := h
    obtain ⟨a',w',f',k',l'⟩ := g
    cases segment_unique f f' rfl
    cases segment_unique k k' rfl
    split at l
    · rename_i test
      rw [if_pos test] at l'
      obtain ⟨v,y,z,i,j,back,tail⟩ := l
      obtain ⟨v',y',z',i',j',back',tail'⟩ := l'
      cases segment_unique i i' rfl
      cases SeenDropTail.RISCV64.unique j j'
      cases segment_unique back back' rfl
      exact ih tail tail'
    · rename_i test
      rw [if_neg test] at l'
      exact segment_unique l l' rfl

theorem unique {c : Call} {s t u : Machine} (h : Run c s t) (g : Run c s u) : t = u := by
  obtain ⟨a,f,l⟩ := h
  obtain ⟨a',f',l'⟩ := g
  cases segment_unique f f' rfl
  exact loopUnique l l'

end Libp2p.SeenExpire.RISCV64
