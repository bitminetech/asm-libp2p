import Proofs.MplexFrameRISCV64Setup
import Models.MplexFrameRISCV64Create
import Proofs.StreamNewRISCV64Equal
import Proofs.MplexFrameSlot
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


theorem createOwned (e : Boundary c p s) {x : Word} (hx : c.createArea x) : c.owned x := by
  rcases hx with h|h|h
  · exact .inl (nestedStack h)
  · exact .inr (.inl h)
  · exact .inl (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ h)

theorem invokeCreate (e : Boundary c p s) (env : CreateEnvironment c p s)
    (valid : StreamNew.Valid c.a.q.stream) (extent : c.a.q.stream.extent = c.a.extent)
    (h : Held c p s t) (site : CreateSite c t)
    (prev : preparedState c.a (view p s) (project c.a (view p t)))
    (input : ReadOnly c.a (view p t))
    (off : (view p t).read64 (c.frame+48) = word (offset c.a.q))
    (pos : (view p t).read64 (c.frame+64) = StreamNew.conn c.a.q.stream)
    (wire : (view p t).read64 (c.frame+72) = c.a.q.stream.wire)
    (flags : (view p t).read64 (c.frame+80) = c.a.q.stream.flags) :
    ∃ u, CreateRun c p t u ∧ At c p s u (c.base+192) ∧
      createState c p c.a.q.stream (preparedState c.a (view p s)) (project c.a (view p u)) ∧
      ReadOnly c.a (view p u) ∧ (view p u).read64 (c.frame+48) = word (offset c.a.q) ∧
      (view p u).read64 (c.frame+88) = StreamNew.slot c.a.q.stream := by
  obtain ⟨entry,inside⟩ := env t h.stable h.frame site prev pos wire flags
  obtain ⟨_,_,bound,_⟩ := StreamNew.RISCV64.equal.termination _ _ _ entry
  have sep : disjoint c.a.state c.a.q.stream.extent (c.frame+88) 8 := by
    rw [extent]
    exact fun y hy hz => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hz) (Args.writesData (.inl hy))

  obtain ⟨u,run,sy,pc,sp,_,_,mem,foot⟩ := StreamNew.RISCV64.verified entry
  unfold StreamNew.RISCV64.Matches at mem
  have stable : Stable p s u := by
    refine ⟨?_,sy.tags.trans h.stable.tags,sy.effects.trans h.stable.effects,
      sy.cycles.trans h.stable.cycles,sy.choices.trans h.stable.choices,h.stable.ordinary.trans sy.ordinary,?_⟩
    · intro j hj fc ms
      exact (sy.registers j (by cases j <;> first | rfl | contradiction)).trans (h.stable.registers _ hj fc ms)
    · rw [sy.registers .fcsr rfl,sy.registers .mstatus rfl];exact h.stable.control
  have outside (x : Word) (hx : ¬c.createArea x) : u.mem[x.toNat]? = t.mem[x.toNat]? := by
    apply foot
    intro y hy eq
    rw [e.flat] at eq
    exact hx (eq.symm ▸ inside _ hy)
  have change (x : Word) (hx : ¬c.createArea x) : (view p u).read8 x = (view p t).read8 x :=
    asByte e (outside x hx)
  have frame : Same c p s u := fun x ord hx =>
    (outside x (fun g => hx (createOwned e g))).trans (h.frame x ord hx)

  have keepLocal (j : Nat) (slot : c.localWord (c.frame+word j)) (fit : j < 64) :
      (view p u).read64 (c.frame+word j) = (view p t).read64 (c.frame+word j) := by
    apply Unchanged.whole
    intro y hy
    apply change
    rintro (hn|hw|hout)
    · exact e.splitStack y (hy.slice (by omega)) hn
    · exact e.stackApart y (e.slot _ slot y hy) (Args.writesData (.inl hw))
    · exact separateOffsets (i:=j) (j:=88) (m:=8) (n:=8) c.frame
        (by omega) (by decide) (.inl (by omega)) y hy hout
  have saved : Slots c s (view p u) := by
    apply h.saved.retain
    intro j lo hi a
    exact keepLocal j ⟨j,lo,by omega,a,rfl⟩ (by omega)
  have arg : Unchanged (view p t) (view p u) c.a.input 24 := by
    intro x hx
    have data := Args.data_of (a:=c.a) (p:=c.a.input) (n:=24) (by simp [Args.buffers]) hx
    apply change
    rintro (hn|hw|hout)
    · exact e.stackApart x (nestedStack hn) data
    · exact e.geometry.apart x hw hx
    · exact e.stackApart x (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hout) data
  have readOnly : ReadOnly c.a (view p u) :=
    ⟨(Unchanged.whole (fun x hx => arg x (hx.within (by decide)))).trans input.selected,
     (arg.part (i:=8) (k:=8) (by decide)).whole.trans input.header,
     (arg.part (i:=16) (k:=8) (by decide)).whole.trans input.length⟩
  refine ⟨u,⟨entry,site,run,bound⟩,⟨⟨stable,frame,saved⟩,pc,sp⟩,⟨t,prev,site,pos,wire,flags,?_⟩,
    readOnly,(keepLocal 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans off,?_⟩

  · rw [viewEq (p:=p) mem]
  · rw [viewEq (p:=p) mem]
    exact createdSlot (view p) (storeWord p) (writeView e)
      _ valid _ _ sep (StreamNew.RISCV64.setupMem (c.allocate c.a.q.stream) p t)

end Libp2p.MplexFrame.RISCV64
