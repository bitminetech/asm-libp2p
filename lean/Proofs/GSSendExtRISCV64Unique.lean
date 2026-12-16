import Proofs.GSPushRISCV64Equal
import Proofs.GSRpcRISCV64Equal
import Proofs.GSAllocRISCV64Equal
import Requirements.GSSendExtRISCV64Equal

noncomputable section
namespace Libp2p.GSSendExt.RISCV64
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



theorem unique {c : Call} {p : Mapping} {s t u : Machine}
    (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨x,y,l,m,n⟩ := h
  obtain ⟨x',y',l',m',n'⟩ := g
  cases segment_unique l l' rfl
  suffices y = y' by cases this; exact segment_unique n n' rfl
  by_cases flag : c.q.enabled = 0 <;> simp only [Body,flag,↓reduceIte] at m m'
  · exact m.trans m'.symm
  obtain ⟨v,w,z,first,_,call,nextStep,rest⟩ := m
  obtain ⟨v',w',z',first',_,call',nextStep',rest'⟩ := m'
  cases segment_unique first first' rfl
  cases GSRpc.RISCV64.unique call call'
  cases segment_unique nextStep nextStep' rfl
  by_cases skip : place c.q = 0 <;> simp only [Dispatch,skip,↓reduceIte] at rest rest'
  · exact rest.trans rest'.symm
  obtain ⟨i,a,_,c⟩ := rest
  obtain ⟨i',a',_,c'⟩ := rest'
  cases segment_unique a a' rfl
  exact GSPush.RISCV64.unique c c'

end Libp2p.GSSendExt.RISCV64
