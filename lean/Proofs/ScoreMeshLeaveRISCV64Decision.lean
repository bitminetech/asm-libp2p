import Proofs.ScoreMeshLeaveRISCV64Entry

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open BehaviourPenalty (sign isNaN)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

def Decision (c : Call) (p : Mapping) (s t : Machine) :=
  if Binary64.rvLess c.q.deliveries c.q.threshold then Operands c p s t 35
  else At c p s t 155 (saved c p s) (afterCompare c.q (controls s))

def exceptionTrace (c : Call) := invalidTrace c ++ [event c.base 154]

theorem exceptionBound (c : Call) : Bounded c 2 (exceptionTrace c) :=
  (invalidTraceBound c).append (b := 1) ⟨Nat.le_refl _,safeEvent (emptySafe c) _⟩

theorem exception (e : Boundary c p s) (h : At c p s t 153 (saved c p s) (controls s)) :
    ∃ u, Segment c.base c.caller t (exceptionTrace c) u ∧
      At c p s u 155 (saved c p s) (raised (controls s) 16) := by
  obtain ⟨v,start,⟨l,sp,mem,fc⟩,src⟩ := invalid e h
  obtain ⟨u,step,live,kept,ctl,reg⟩ := accrue (j:=155) e l 16 src rfl rfl
  rw [fc] at ctl
  exact ⟨u,start.append (step (.done _)),live,(reg _ (by decide) (by decide) (by decide) (by decide)).trans sp,
    kept.trans mem,ctl⟩

theorem comparePath (c : Call) :
    ∃ xs, Bounded c 13 xs ∧ ∀ {p s t}, Boundary c p s → Operands c p s t 19 →
      ∃ u, Segment c.base c.caller t xs u ∧ Decision c p s u := by
  cases nx : isNaN c.q.deliveries
  case true =>
    refine ⟨_,((cmpBadFirstTraceBound c).append (exceptionBound c)).weaken (by decide),?_⟩
    intro p s t e h
    obtain ⟨entry,a10,a13,a14⟩ := h
    obtain ⟨u,seg,res⟩ := cmpBadFirst e entry a13 a14
      ((nanTest _).trans nx)
    obtain ⟨v,last,out⟩ := exception e res
    refine ⟨v,seg.append last,?_⟩
    simpa [Decision,afterCompare,Binary64.rvLess,nx] using out
  cases ny : isNaN c.q.threshold
  case true =>
    refine ⟨_,((cmpBadSecondTraceBound c).append (exceptionBound c)).weaken (by decide),?_⟩
    intro p s t e h
    obtain ⟨entry,a10,a13,a14⟩ := h
    obtain ⟨u,seg,res⟩ := cmpBadSecond e entry a13 a14
      ((nanTest _).trans nx) ((nanTest _).trans ny)
    obtain ⟨v,last,out⟩ := exception e res
    refine ⟨v,seg.append last,?_⟩
    simpa [Decision,afterCompare,Binary64.rvLess,nx,ny] using out
  cases zz : (Decay.isZero c.q.deliveries && Decay.isZero c.q.threshold)
  case true =>
    refine ⟨_,(cmpZerosTraceBound c).weaken (by decide),?_⟩
    intro p s t e h
    obtain ⟨entry,a10,a13,a14⟩ := h
    obtain ⟨u,seg,res⟩ := cmpZeros e entry a13 a14
      ((nanTest _).trans nx) ((nanTest _).trans ny) ((bothZero _ _).trans zz)
    refine ⟨u,seg,?_⟩
    simpa [Decision,afterCompare,Binary64.rvLess,nx,ny,zz] using res
  cases opp : (sign c.q.deliveries != sign c.q.threshold)
  case true =>
    cases sg : sign c.q.deliveries
    case false =>
      refine ⟨_,(cmpOppositeNoTraceBound c).weaken (by decide),?_⟩
      intro p s t e h
      obtain ⟨entry,a10,a13,a14⟩ := h
      obtain ⟨u,seg,res⟩ := cmpOppositeNo e entry a13 a14
        ((nanTest _).trans nx) ((nanTest _).trans ny) ((bothZero _ _).trans zz) ((negative _).trans ((Sum.xorSign _ _).trans opp)) (by rw [nonnegative,sg];rfl)
      refine ⟨u,seg,?_⟩
      unfold Decision Binary64.rvLess
      rw [opp]
      simpa [Decision,afterCompare,Binary64.rvLess,nx,ny,zz,sg] using res
    refine ⟨_,(cmpOppositeYesTraceBound c).weaken (by decide),?_⟩
    intro p s t e h
    obtain ⟨entry,a10,a13,a14⟩ := h
    obtain ⟨u,seg,res⟩ := cmpOppositeYes e entry a10 a13 a14
      ((nanTest _).trans nx) ((nanTest _).trans ny) ((bothZero _ _).trans zz) ((negative _).trans ((Sum.xorSign _ _).trans opp)) (by rw [nonnegative,sg];rfl)
    refine ⟨u,seg,?_⟩
    unfold Decision Binary64.rvLess
    rw [opp]
    simpa [Decision,afterCompare,Binary64.rvLess,nx,ny,zz,sg] using res
  cases sg : sign c.q.deliveries
  · cases less : decide (c.q.deliveries < c.q.threshold)
    case false =>
      refine ⟨_,(cmpPlusNoTraceBound c).weaken (by decide),?_⟩
      intro p s t e h
      obtain ⟨entry,a10,a13,a14⟩ := h
      obtain ⟨u,seg,res⟩ := cmpPlusNo e entry a13 a14
        ((nanTest _).trans nx) ((nanTest _).trans ny) ((bothZero _ _).trans zz) ((negative _).trans ((Sum.xorSign _ _).trans opp)) ((negative _).trans sg) (by rw [rangeTest,less];rfl)
      refine ⟨u,seg,?_⟩
      unfold Decision Binary64.rvLess
      rw [opp]
      simpa [Decision,afterCompare,Binary64.rvLess,nx,ny,zz,sg,less] using res
    refine ⟨_,(cmpPlusYesTraceBound c).weaken (by decide),?_⟩
    intro p s t e h
    obtain ⟨entry,a10,a13,a14⟩ := h
    obtain ⟨u,seg,res⟩ := cmpPlusYes e entry a10 a13 a14
      ((nanTest _).trans nx) ((nanTest _).trans ny) ((bothZero _ _).trans zz) ((negative _).trans ((Sum.xorSign _ _).trans opp)) ((negative _).trans sg) (by rw [rangeTest,less];rfl)
    refine ⟨u,seg,?_⟩
    unfold Decision Binary64.rvLess
    rw [opp]
    simpa [Decision,afterCompare,Binary64.rvLess,nx,ny,zz,sg,less] using res
  · cases less : decide (c.q.threshold < c.q.deliveries)
    case false =>
      refine ⟨_,(cmpMinusNoTraceBound c).weaken (by decide),?_⟩
      intro p s t e h
      obtain ⟨entry,a10,a13,a14⟩ := h
      obtain ⟨u,seg,res⟩ := cmpMinusNo e entry a13 a14
        ((nanTest _).trans nx) ((nanTest _).trans ny) ((bothZero _ _).trans zz) ((negative _).trans ((Sum.xorSign _ _).trans opp)) ((negative _).trans sg) (by rw [rangeTest,less];rfl)
      refine ⟨u,seg,?_⟩
      unfold Decision Binary64.rvLess
      rw [opp]
      simpa [Decision,afterCompare,Binary64.rvLess,nx,ny,zz,sg,less] using res
    refine ⟨_,(cmpMinusYesTraceBound c).weaken (by decide),?_⟩
    intro p s t e h
    obtain ⟨entry,a10,a13,a14⟩ := h
    obtain ⟨u,seg,res⟩ := cmpMinusYes e entry a10 a13 a14
      ((nanTest _).trans nx) ((nanTest _).trans ny) ((bothZero _ _).trans zz) ((negative _).trans ((Sum.xorSign _ _).trans opp)) ((negative _).trans sg) (by rw [rangeTest,less];rfl)
    refine ⟨u,seg,?_⟩
    unfold Decision Binary64.rvLess
    rw [opp]
    simpa [Decision,afterCompare,Binary64.rvLess,nx,ny,zz,sg,less] using res

end Libp2p.ScoreMeshLeave.RISCV64
