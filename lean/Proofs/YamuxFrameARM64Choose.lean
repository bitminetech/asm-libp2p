import Proofs.YamuxFrameARM64StreamStable
import Proofs.YamuxFrameARM64Invoke0
import Models.YamuxFrameARM64Choose
import Proofs.YamuxStreamARM64Equal
import Proofs.YamuxFrameSlot

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem chooseOwned (e : Boundary c s) {x : Word} (hx : c.chooseArea x) : c.owned x := by
  rcases hx with h|h|h
  · exact .inl (nestedStack h)
  · exact .inr (.inl h)
  · exact .inl (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ h)

theorem invokeChoose (e : Boundary c s) (env : ChooseEnvironment c s)
    (valid : YamuxStream.Valid c.a.q.stream) (extent : c.a.q.stream.stream.extent = c.a.extent)
    (h : Held c s t) (site : ChooseSite c t)
    (prev : initial c.a s.mem (project c.a t.mem))
    (input : Fields c.a c.frame t.mem)
    (pos : t.mem.read64 (c.frame+64) = YamuxStream.conn c.a.q.stream)
    (wire : t.mem.read64 (c.frame+72) = c.a.q.stream.stream.wire)
    (flags : t.mem.read64 (c.frame+80) = c.a.q.stream.side) :
    ∃ u, ChooseRun c t u ∧ At c s u (c.base+328) ∧
      chooseState c c.a.q.stream (initial c.a s.mem) (project c.a u.mem) ∧
      Fields c.a c.frame u.mem ∧
      u.mem.read64 (c.frame+88) = lookup c.a.q := by
  obtain ⟨entry,inside,nested⟩ := env t h.frame h.live site prev pos wire flags
  obtain ⟨last,_,uniq,bnd⟩ := YamuxStream.ARM64.equal.termination _ _ _ entry
  have sep : disjoint c.a.state c.a.q.stream.stream.extent (c.frame+88) 8 := by
    rw [extent]
    exact fun y hy hz => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hz) (Args.writesData (.inl hy))

  obtain ⟨u,run,abi,_,foot,mem⟩ := YamuxStream.ARM64.frameVerified entry
  have uniqueLast := uniq u run
  subst last
  have bound := bnd
  obtain ⟨pc,eq,regs⟩ := abi
  have outside (x : Word) (hx : ¬c.chooseArea x) : u.mem.cells x = t.mem.cells x :=
    foot.2.2.2 _ (fun inner => hx (inside _ inner))
  have change (x : Word) (hx : ¬c.chooseArea x) : u.mem.read8 x = t.mem.read8 x := by
    simp only [Memory.read8,outside x hx]
  have frame : Same c s u.mem := by
    exact ⟨fun x hx => (outside x (fun g => hx (chooseOwned e g))).trans (h.frame.cells x hx),
      fun a n ok => foot.2.1 a n (h.frame.read a n ok),
      fun a n ok => (foot.2.2.1 a n).trans (h.frame.write a n ok)⟩
  have live : u.status = t.status := by have hs := congrArg State.status eq; exact hs
  have sp : u.sp = t.sp := by have hs := congrArg State.sp eq; exact hs
  have keep : kept s u := by
    refine ⟨?_,?_,?_⟩
    · apply Eq.trans _ h.keep.1
      unfold retained ScoreMeshLeave.ARM64.retained
      rw [show ambient u = ambient t from eq]
    · intro j lo hi
      refine (regs j ?_).trans (h.keep.2.1 j lo hi)
      omega
    · intro j lo hi
      have v := congrArg (fun a : State => a.readVReg128 j) eq
      exact v.trans (h.keep.2.2 j lo hi)

  have keepLocal (j : Nat) (slot : c.localWord (c.frame+word j)) (fit : j+8 ≤ 256) (ne : j ≠ 88) :
      u.mem.read64 (c.frame+word j) = t.mem.read64 (c.frame+word j) := by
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
  have saved : Slots c s u.mem := by
    apply h.saved.retain
    intro j lo hi a
    exact keepLocal j ⟨j,lo,by omega,a,rfl⟩ (by omega) (by omega)
  have arg : Unchanged t.mem u.mem c.a.input 8 := by
    intro x hx
    have data := Args.data_of (a:=c.a) (p:=c.a.input) (n:=8) (by simp [Args.buffers]) hx
    apply change
    rintro (hn|hw|hout)
    · exact e.stackApart x (nestedStack hn) data
    · exact e.geometry.apart x hw hx
    · exact e.stackApart x (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hout) data
  have data : Fields c.a c.frame u.mem :=
    ⟨⟨arg.whole.trans input.selected⟩,
     (keepLocal 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.saved,
     (keepLocal 40 ⟨40,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.size,
     (keepLocal 104 ⟨104,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.kindAt,
     (keepLocal 112 ⟨112,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.flagsAt⟩
  have sameResult (x : Word) (hx : ¬c.nested x) :
      u.mem.read8 x = (id (YamuxStream.reference Memory.write64 Memory.write32 c.a.state (c.frame+88) c.a.q.stream t.mem)).read8 x := by
    have z := mem x (fun a => hx (nested _ a))
    rw [show YamuxStream.ARM64.ptr t = c.a.state from site.state,
        show YamuxStream.ARM64.out t = c.frame+88 from site.output] at z
    exact z
  refine ⟨u,⟨entry,site,run,bound⟩,⟨⟨live.trans h.live,frame,keep,saved⟩,pc.trans site.link,sp.trans site.stack⟩,⟨t,prev,site,pos,wire,flags,?_⟩,
    data,?_⟩
  · exact funext fun x => (sameResult x.val (fun h => e.stackApart _ (nestedStack h) x.property)).symm
  · refine Eq.trans (Unchanged.whole (m:=(id (YamuxStream.reference Memory.write64 Memory.write32 c.a.state (c.frame+88) c.a.q.stream t.mem)))
      (fun x hx => sameResult x (e.splitStack _ (hx.slice (i:=88) (by decide))))) ?_
    apply selectedSlot id Memory.write64 Memory.write32 writeView _ _ valid _ _ sep t.mem
    intro m a w x hx
    have h := MuxRst.ARM64.write32_outside m a x w (fun j he => hx ⟨j.val,j.isLt,he⟩)
    simp only [id,Memory.read8,h]

end Libp2p.YamuxFrame.ARM64
