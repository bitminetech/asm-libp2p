import Proofs.YamuxFrameX86_64Invoke0
import Models.YamuxFrameX86_64Choose
import Proofs.YamuxStreamX86_64Equal
import Proofs.YamuxFrameSlot

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem chooseOwned (e : Boundary rights c s) {x : Word} (hx : c.chooseArea x) : c.owned x := by
  rcases hx with h|h|h
  · exact .inl (nestedStack h)
  · exact .inr (.inl h)
  · exact .inl (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ h)

theorem invokeChoose (e : Boundary rights c s) (env : ChooseEnvironment rights c s)
    (valid : YamuxStream.Valid c.a.q.stream) (extent : c.a.q.stream.stream.extent = c.a.extent)
    (h : Held c s t) (site : ChooseSite c t)
    (prev : initial c.a (view s.mem) (project c.a (view t.mem)))
    (input : Fields c.a c.frame (view t.mem))
    (pos : (view t.mem).read64 (c.frame+64) = YamuxStream.conn c.a.q.stream)
    (wire : (view t.mem).read64 (c.frame+72) = c.a.q.stream.stream.wire)
    (flags : (view t.mem).read64 (c.frame+80) = c.a.q.stream.side) :
    ∃ u, ChooseRun rights c t u ∧ At c s u (c.base+373) ∧
      chooseState c c.a.q.stream (initial c.a (view s.mem)) (project c.a (view u.mem)) ∧
      Fields c.a c.frame (view u.mem) ∧
      (view u.mem).read64 (c.frame+88) = lookup c.a.q := by
  obtain ⟨entry,inside,nested⟩ := env t h.frame h.live site prev pos wire flags
  obtain ⟨last,_,uniq,bnd⟩ := YamuxStream.X86_64.equal.termination _ _ _ _ entry
  have sep : disjoint c.a.state c.a.q.stream.stream.extent (c.frame+88) 8 := by
    rw [extent]
    exact fun y hy hz => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hz) (Args.writesData (.inl hy))

  obtain ⟨u,run,abi,_,foot,mem⟩ := YamuxStream.X86_64.verified entry
  have uniqueLast := uniq u run
  subst last
  have bound := bnd
  obtain ⟨regs,pc,stack,live⟩ := abi
  have change (x : Word) (hx : ¬c.chooseArea x) :
      (view u.mem).read8 x = (view t.mem).read8 x := foot _ (fun k => hx (inside _ k))
  have frame : Same c s u.mem :=
    fun x hx => (foot _ (fun k => hx (chooseOwned e (inside _ k)))).trans (h.frame x hx)
  have same : kept u = kept t := by
    obtain ⟨bx,bp,r12,r13,r14,r15,fs,gs,xm,mx,mm⟩ := regs
    simp only [kept,ScoreMeshLeave.X86_64.saved,bx,bp,r12,r13,r14,r15,fs,gs,xm,mx,mm]
  have sp : u.regs.rsp = c.frame := by rw [stack,site.stack];bv_omega

  have keepLocal (j : Nat) (slot : c.localWord (c.frame+word j)) (fit : j+8 ≤ 256) (ne : j ≠ 88) :
      (view u.mem).read64 (c.frame+word j) = (view t.mem).read64 (c.frame+word j) := by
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
  have saved : Slots c s (view u.mem) := by
    apply h.saved.retain
    intro j lo hi a
    exact keepLocal j ⟨j,lo,by omega,a,rfl⟩ (by omega) (by omega)
  have arg : Unchanged (view t.mem) (view u.mem) c.a.input 8 := by
    intro x hx
    have data := Args.data_of (a:=c.a) (p:=c.a.input) (n:=8) (by simp [Args.buffers]) hx
    apply change
    rintro (hn|hw|hout)
    · exact e.stackApart x (nestedStack hn) data
    · exact e.geometry.apart x hw hx
    · exact e.stackApart x (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hout) data
  have data : Fields c.a c.frame (view u.mem) :=
    ⟨⟨arg.whole.trans input.selected⟩,
     (keepLocal 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.saved,
     (keepLocal 40 ⟨40,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.size,
     (keepLocal 104 ⟨104,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.kindAt,
     (keepLocal 112 ⟨112,by decide,by decide,by decide,rfl⟩ (by decide) (by decide)).trans input.flagsAt⟩
  have sameResult (x : Word) (hx : ¬c.nested x) :
      (view u.mem).read8 x = (byteView (YamuxStream.reference YamuxStream.X86_64.write (fun (m : Mem) a (w : BitVec 32) => m.writeSize .d a (w.setWidth 64)) c.a.state (c.frame+88) c.a.q.stream t.mem)).read8 x := by
    have z := mem x (fun a => hx (nested _ a))
    rw [show YamuxStream.X86_64.ptr t = c.a.state from site.state,
        show YamuxStream.X86_64.out t = c.frame+88 from site.output] at z
    exact z
  refine ⟨u,⟨entry,site,run,bound⟩,⟨⟨live,frame,same.trans h.keep,saved⟩,pc.trans site.link,sp⟩,⟨t,prev,site,pos,wire,flags,?_⟩,
    data,?_⟩
  · exact funext fun x => (sameResult x.val (fun h => e.stackApart _ (nestedStack h) x.property)).symm
  · refine Eq.trans (Unchanged.whole (m:=(byteView (YamuxStream.reference YamuxStream.X86_64.write (fun (m : Mem) a (w : BitVec 32) => m.writeSize .d a (w.setWidth 64)) c.a.state (c.frame+88) c.a.q.stream t.mem)))
      (fun x hx => sameResult x (e.splitStack _ (hx.slice (i:=88) (by decide))))) ?_
    apply selectedSlot byteView YamuxStream.X86_64.write (fun (m : Mem) a (w : BitVec 32) => m.writeSize .d a (w.setWidth 64)) writeView _ _ valid _ _ sep t.mem
    intro m a w x hx
    exact VarintLength.X86_64.writeN_outside m a x (w.setWidth 64) 4 (fun j hj he => hx ⟨j,hj,he⟩)

end Libp2p.YamuxFrame.X86_64
