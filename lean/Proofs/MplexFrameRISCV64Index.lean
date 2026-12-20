import Proofs.MplexFrameRISCV64Setup
import Proofs.MplexFrameRISCV64Invoke1
import Models.MplexFrameRISCV64Index
import Proofs.StreamIndexRISCV64Equal
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem invokeIndex (e : Boundary c p s) (env : IndexEnvironment c p s)
    (h : Held c p s t) (site : SlotIndexSite c t)
    (prev : preparedState c.a (view p s) (project c.a (view p t)))
    (key : (view p t).read64 (c.frame+88) = lookup c.a.q) :
    ∃ u, IndexRun c p t u ∧ At c p s u (c.base+272) ∧
      (view p u) = (view p t).write64 (c.frame+96) (index c.a.q) := by
  obtain ⟨entry,table⟩ := env t h.stable h.frame site prev key

  have output : c.resolve.result p t = index c.a.q := by
    change word (StreamIndex.slotIndex (loadWord p t (c.a.state+1312)).toNat
      (loadWord p t (c.frame+88)).toNat) = _
    rw [readView,readView,table,key]
    rfl
  obtain ⟨u,run,pc,det⟩ := StreamIndex.RISCV64.equal.termination _ _ _ entry
  obtain ⟨a,ar,_,regs⟩ := StreamIndex.RISCV64.equal.abi _ _ _ entry
  obtain ⟨b,br,_,ram,_⟩ := StreamIndex.RISCV64.equal.memorySafety _ _ _ entry
  obtain ⟨f,fr,tags,effects,cycles,choices⟩ := StreamIndex.RISCV64.equal.effects _ _ _ entry
  obtain ⟨v,vr,_,result,_⟩ := StreamIndex.RISCV64.equal.reference _ _ _ entry
  have ea := (det a _ ar).1
  have eb := (det b _ br).1
  have ef := (det f _ fr).1
  have ev := (det v _ vr).1
  subst a b f v

  have stable : Stable p s u := by
    refine ⟨?_,tags.trans h.stable.tags,effects.trans h.stable.effects,cycles.trans h.stable.cycles,
      choices.trans h.stable.choices,h.stable.ordinary.trans ram,?_⟩
    · intro j hj fc ms
      exact (regs j (by cases j <;> first | rfl | contradiction)).trans (h.stable.registers _ hj fc ms)
    · rw [regs .fcsr rfl,regs .mstatus rfl];exact h.stable.control
  unfold StreamIndex.RISCV64.referenceMemory at result
  rw [output] at result
  have raw : u.mem = (storeWord p t (c.frame+96) (index c.a.q)).mem := result
  have frame : Same c p s u := by
    intro x ord outside
    rw [raw]
    exact Same.store e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _ x ord outside
  have post := (viewEq (p:=p) raw).trans (writeView e _ _ _)
  refine ⟨u,⟨entry,site,key,run⟩,⟨⟨stable,frame,?_⟩,pc,
    (regs .x2 rfl).trans site.stack⟩,post⟩
  rw [post]
  exact Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) _



end Libp2p.MplexFrame.RISCV64
