import Proofs.YamuxFrameRISCV64Invoke0
import Models.YamuxFrameRISCV64Choose
import Proofs.YamuxStreamRISCV64Equal
import Proofs.YamuxFrameSlot
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem chooseOwned (e : Boundary c p s) {x : Word} (hx : c.chooseArea x) : c.owned x := by
  rcases hx with h|h|h
  · exact .inl (nestedStack h)
  · exact .inr (.inl h)
  · exact .inl (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ h)

theorem invokeChoose (e : Boundary c p s) (env : ChooseEnvironment c p s)
    (valid : YamuxStream.Valid c.a.q.stream) (extent : c.a.q.stream.stream.extent = c.a.extent)
    (h : Held c p s t) (site : ChooseSite c t)
    (prev : initial c.a (view p s) (project c.a (view p t)))
    (input : Fields c.a c.frame (view p t))
    (pos : (view p t).read64 (c.frame+64) = YamuxStream.conn c.a.q.stream)
    (wire : (view p t).read64 (c.frame+72) = c.a.q.stream.stream.wire)
    (flags : (view p t).read64 (c.frame+80) = c.a.q.stream.side) :
    ∃ u, ChooseRun c p t u ∧ At c p s u (c.base+320) ∧
      chooseState c p c.a.q.stream (initial c.a (view p s)) (project c.a (view p u)) ∧
      Fields c.a c.frame (view p u) ∧
      (view p u).read64 (c.frame+88) = lookup c.a.q := by
  obtain ⟨entry,inside,nested⟩ := env t h.stable h.frame site prev pos wire flags
  obtain ⟨_,_,bound,_⟩ := YamuxStream.RISCV64.equal.termination _ _ _ entry
  have sep : disjoint c.a.state c.a.q.stream.stream.extent (c.frame+88) 8 := by
    rw [extent]
    exact fun y hy hz => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hz) (Args.writesData (.inl hy))

  obtain ⟨u,run,sy,pc,sp,_,_,foot,mem⟩ := YamuxStream.RISCV64.verified entry
  have stable : Stable p s u := by
    refine ⟨?_,sy.tags.trans h.stable.tags,sy.effects.trans h.stable.effects,
      sy.cycles.trans h.stable.cycles,sy.choices.trans h.stable.choices,h.stable.ordinary.trans sy.ordinary,?_⟩
    · intro j hj fc ms
      exact (sy.registers j (by cases j <;> first | rfl | contradiction)).trans (h.stable.registers _ hj fc ms)
    · rw [sy.registers .fcsr rfl,sy.registers .mstatus rfl];exact h.stable.control
  have outside (x : Word) (hx : ¬c.chooseArea x) : u.mem[x.toNat]? = t.mem[x.toNat]? := by
    apply foot
    intro y hy eq
    rw [e.flat] at eq
    exact hx (eq.symm ▸ inside _ hy)
  have change (x : Word) (hx : ¬c.chooseArea x) : (view p u).read8 x = (view p t).read8 x :=
    asByte e (outside x hx)
  have frame : Same c p s u := fun x ord hx =>
    (outside x (fun g => hx (chooseOwned e g))).trans (h.frame x ord hx)

  have keepLocal (j : Nat) (slot : c.localWord (c.frame+word j)) (fit : j+8 ≤ 256) (ne : j ≠ 88) :
      (view p u).read64 (c.frame+word j) = (view p t).read64 (c.frame+word j) := by
    have al : j % 8 = 0 := by
      obtain ⟨k,lo,hi,a,hk⟩ := slot
      have hj := congrArg BitVec.toNat ((BitVec.add_right_inj c.frame).mp hk)
      simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show k < 2^64 by omega)] at hj
      omega
    apply Unchanged.whole
    intro y hy
    apply change
    rintro (hn|hw|hout)
    · exact e.splitStack y (hy.slice (by omega)) hn
    · exact e.stackApart y (e.slot _ slot y hy) (Args.writesData (.inl hw))
    · exact separateOffsets (i:=j) (j:=88) (m:=8) (n:=8) c.frame
        (by omega) (by decide) (by omega) y hy hout
  have saved : Slots c s (view p u) := by
    apply h.saved.retain
    intro j lo hi a
    exact keepLocal j ⟨j,lo,by omega,a,rfl⟩ (by omega) (by omega)
  have arg : Unchanged (view p t) (view p u) c.a.input 8 := by
    intro x hx
    have data := Args.data_of (a:=c.a) (p:=c.a.input) (n:=8) (by simp [Args.buffers]) hx
    apply change
    rintro (hn|hw|hout)
    · exact e.stackApart x (nestedStack hn) data
    · exact e.geometry.apart x hw hx
    · exact e.stackApart x (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hout) data
  have data : Fields c.a c.frame (view p u) :=
    ⟨⟨arg.whole.trans input.selected⟩,
     (keepLocal 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.saved,
     (keepLocal 40 ⟨40,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.size,
     (keepLocal 104 ⟨104,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.kindAt,
     (keepLocal 112 ⟨112,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.flagsAt⟩
  have sameResult (x : Word) (hx : ¬c.nested x) :
      (view p u).read8 x = ((view p) (YamuxStream.reference (storeWord p) (YamuxStream.RISCV64.storeShort p) c.a.state (c.frame+88) c.a.q.stream t)).read8 x := by
    apply asByte e
    apply mem
    intro a h eq
    rw [e.flat] at eq
    exact hx (eq.symm ▸ nested _ h)
  refine ⟨u,⟨entry,site,run,bound⟩,⟨⟨stable,frame,saved⟩,pc,sp⟩,⟨t,prev,site,pos,wire,flags,?_⟩,
    data,?_⟩
  · exact funext fun x => (sameResult x.val (fun h => e.stackApart _ (nestedStack h) x.property)).symm
  · refine Eq.trans (Unchanged.whole (m:=((view p) (YamuxStream.reference (storeWord p) (YamuxStream.RISCV64.storeShort p) c.a.state (c.frame+88) c.a.q.stream t)))
      (fun x hx => sameResult x (e.splitStack _ (hx.slice (i:=88) (by decide))))) ?_
    apply selectedSlot (view p) (storeWord p) (YamuxStream.RISCV64.storeShort p) (writeView e) _ _ valid _ _ sep t
    intro m a w x hx
    apply asByte e
    unfold YamuxStream.RISCV64.storeShort
    rw [e.flat]
    exact MuxRst.RISCV64.patchU32_outside m a w x (fun j hj he => hx ⟨j,hj,he⟩)

end Libp2p.YamuxFrame.RISCV64
