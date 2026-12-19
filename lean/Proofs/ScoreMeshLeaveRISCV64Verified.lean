import Proofs.ScoreMeshLeaveRISCV64Unique
import Proofs.ScoreMeshLeaveRISCV64Select
import Proofs.ScoreMeshLeaveRISCV64Post

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

def childTrace (c : Call) : ChildEvents :=
  let d := (deficit c).1
  let values := Decay.RISCV64.afterLoads d d 0
  let path := (Decay.RISCV64.runUntil Decay.RISCV64.sites 546 123 10 values).map Prod.fst
  Decay.RISCV64.observations c.child ([0,4,8] ++ path.getD [] ++ [546,550,554,556])

theorem traceIsPublic (e : Boundary c p s) (h : Prepared c p s t) :
    Decay.RISCV64.callTrace c.child p t = childTrace c := by
  obtain ⟨a,b,k⟩ := h.inputs e
  have inputs : Decay.RISCV64.loaded c.child p t =
      Decay.RISCV64.afterLoads (deficit c).1 (deficit c).1 0 := by
    change Decay.RISCV64.afterLoads (loadWord p t c.frame) (loadWord p t (c.frame+8))
      (loadWord p t (c.frame+16)) = _
    rw [a,b,k]
  rw [Decay.RISCV64.callTrace,inputs]
  rfl

structure Complete (c : Call) (p : Mapping) (s : Machine)
    (xs : Events) (ys : ChildEvents) (zs : Events) (t : Machine) : Prop where
  checked : Checked c p s xs ys zs t
  abi : ABI c p s t
  value : Value c p s t
  front : Safe c xs
  middle : Traffic c ys
  rear : Safe c zs
  bound : xs.length + ys.length + zs.length ≤ 990

theorem verified (c : Call) :
    ∃ xs ys zs, ∀ {p s}, Boundary c p s → ∃ t, Complete c p s xs ys zs t := by
  obtain ⟨pre,preBound,select⟩ := selectPath c
  by_cases on : charge .riscv64 c.q
  · obtain ⟨next,nextBound,make⟩ := prepare c
    obtain ⟨last,lastBound,finish⟩ := finishPenalty c on
    refine ⟨pre++next,childTrace c,last,?_⟩
    intro p s e
    obtain ⟨v,start,h⟩ := select e
    rw [Selected,if_pos on] at h
    obtain ⟨w,mid,ready⟩ := make e h
    obtain ⟨r,call,after⟩ := resume e ready
    obtain ⟨u,stop,abi,value⟩ := finish e after
    obtain ⟨_,_,_,_,_,len⟩ := Decay.RISCV64.equal.termination _ _ _ ready.entry
    obtain ⟨_,_,_,_,ok⟩ := Decay.RISCV64.equal.memorySafety _ _ _ ready.entry
    have front := preBound.append nextBound
    rw [← traceIsPublic e ready]
    exact ⟨u,.square (start.append mid) ready.entry call stop abi.2.1,abi,value,front.safe,ok,
      lastBound.safe,by have := front.length;have := lastBound.length;omega⟩
  · refine ⟨pre++epilogue c,[],[],?_⟩
    intro p s e
    obtain ⟨v,start,h⟩ := select e
    rw [Selected,if_neg on] at h
    obtain ⟨u,stop,abi,value⟩ := finishSkip e on h
    have front := preBound.append (epilogueBound c)
    exact ⟨u,.direct (start.append stop) abi.2.1,abi,value,front.safe,(by intro _ h;cases h),
      emptySafe c,by simp only [List.length_nil];have := front.length;omega⟩

end Libp2p.ScoreMeshLeave.RISCV64
