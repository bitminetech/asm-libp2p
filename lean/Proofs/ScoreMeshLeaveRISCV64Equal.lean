import Proofs.ScoreMeshLeaveRISCV64Verified

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

theorem footprint (e : Boundary c p s) (v : Value c p s t) : Footprint c p s t := by
  have base : Delta p c.owned s s := Delta.refl _ _ _
  have delta : Delta p c.owned s (result c p s) := by
    unfold result applyUpdate
    split
    · have ok : c.writable (c.cell+40) := .inr rfl
      exact Delta.word e base ok (wordOwned e ok) _
    exact base
  exact delta.chain (Q:=c.localMem.Contains) v.1 (fun _ x => .inl x)

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t e f
  obtain ⟨xs,ys,zs,all⟩ := verified c
  obtain ⟨u,a⟩ := all e
  obtain ⟨v,b⟩ := all f
  refine ⟨xs,ys,zs,u,v,a.checked.run,b.checked.run,?_⟩
  intro _ _ _ _ _ _ _ _ h k
  obtain ⟨rfl,rfl,rfl,rfl⟩ := a.checked.unique e h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := b.checked.unique f k
  exact ⟨rfl,rfl,rfl,a.value.2.1.trans b.value.2.1.symm⟩

theorem checked (e : Boundary c p s) :
    ∃ xs ys zs t, Run c p s xs ys zs t ∧ Complete c p s xs ys zs t := by
  obtain ⟨xs,ys,zs,all⟩ := verified c
  obtain ⟨u,h⟩ := all e
  exact ⟨_,_,_,u,h.checked.run,h⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,_,_,_,run,h⟩ := checked e
    exact ⟨_,_,_,_,run,footprint e h.value,h.front,h.middle,h.rear⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,_,_,_,run,h⟩ := checked e
    exact ⟨_,_,_,_,run,h.abi,h.value⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,Decay.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨_,_,_,_,run,h⟩ := checked e
  · exact ⟨_,_,_,_,run,h.value,h.value.2.1⟩
  · exact ⟨_,_,_,_,run,h.abi⟩
  · exact ⟨_,_,_,_,run,h.bound,h.abi.2.1,fun _ _ _ _ other => h.checked.unique e other⟩
  · exact ⟨_,_,_,_,run,h.value,footprint e h.value⟩

end Libp2p.ScoreMeshLeave.RISCV64
