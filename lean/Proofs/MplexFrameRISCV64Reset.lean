import Proofs.MplexFrameRISCV64Setup
import Models.MplexFrameRISCV64Reset
import Proofs.MuxRstRISCV64Equal
import Proofs.ShellPollSetRISCV64Boundary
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


theorem queueWithin (e : Boundary c p s) {a : Word} (h : covers (c.a.connection+1632) 32 a) : c.a.writes a :=
  .inl ((h.slice (i:=1632) (m:=1680) (by decide)).slice e.geometry.valid)

theorem invokeReset (e : Boundary c p s) {before : States c.a} (env : ResetEnvironment c p s before)
    (h : Held c p s t) (site : ResetSite c t)
    (prev : before (project c.a (view p t)))
    (key : (view p t).read64 (c.frame+64) = c.a.q.header+5) :
    ∃ u, ResetRun c p t u ∧ At c p s u (c.base+248) ∧
      resetState c p c.a.q.resets (c.a.q.header+5) before (project c.a (view p u)) := by
  obtain ⟨entry,count⟩ := env t h.stable h.frame site prev key
  obtain ⟨u,run,pc,det⟩ := MuxRst.RISCV64.equal.termination _ _ _ entry
  obtain ⟨a,ar,_,regs⟩ := MuxRst.RISCV64.equal.abi _ _ _ entry
  obtain ⟨b,br,_,ram,_⟩ := MuxRst.RISCV64.equal.memorySafety _ _ _ entry
  obtain ⟨f,fr,tags,effects,cycles,choices⟩ := MuxRst.RISCV64.equal.effects _ _ _ entry
  obtain ⟨v,vr,_,result⟩ := MuxRst.RISCV64.equal.reference _ _ _ entry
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

  have outside (a : Word) (no : ¬c.a.writes a) : u.mem[a.toNat]? = t.mem[a.toNat]? := by
    rw [result]
    unfold MuxRst.RISCV64.resultState
    split
    next room =>
      have lim := (MuxRst.slot_fits room).2
      unfold MuxRst.queueBytes at lim
      rw [ShellPollSet.RISCV64.patchWord_outside,MuxRst.RISCV64.patchU32_outside]
      · intro j hj eq
        apply no
        apply queueWithin e
        have mat := eq.trans (entry.boundary.slotContiguous j hj).symm
        rw [e.flat,MuxRst.RISCV64.Call.slotAddress,BitVec.add_assoc,←BitVec.ofNat_add] at mat
        exact ⟨_,by omega,mat⟩
      · intro j hj eq
        apply no
        apply queueWithin e
        have mat := eq.trans (entry.boundary.countContiguous j hj).symm
        rw [e.flat] at mat
        exact ⟨j,by omega,mat⟩
    · rfl
  have unchanged : Beyond c (view p t) (view p u) :=
    fun a ha => asByte e (outside a (fun g => ha (.inr g)))
  have frame : Same c p s u :=
    fun a ord no => (outside a (fun g => no (.inr g))).trans (h.frame a ord no)
  refine ⟨u,⟨entry,site,key,run⟩,⟨⟨stable,frame,h.saved.keep e unchanged⟩,pc,
    (regs .x2 rfl).trans site.stack⟩,t,prev,site,key,count,?_⟩
  rw [viewEq (p:=p) result]

end Libp2p.MplexFrame.RISCV64
