import Proofs.MplexFrameX86_64Setup
import Models.MplexFrameX86_64Create
import Proofs.StreamNewX86_64Equal
import Proofs.MplexFrameSlot

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem createOwned (e : Boundary rights c s) {x : Word} (hx : c.createArea x) : c.owned x := by
  rcases hx with h|h|h
  · exact .inl (nestedStack h)
  · exact .inr (.inl h)
  · exact .inl (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ h)

theorem invokeCreate (e : Boundary rights c s) (env : CreateEnvironment rights c s)
    (valid : StreamNew.Valid c.a.q.stream) (extent : c.a.q.stream.extent = c.a.extent)
    (h : Held c s t) (site : CreateSite c t)
    (prev : preparedState c.a (view s.mem) (project c.a (view t.mem)))
    (input : ReadOnly c.a (view t.mem))
    (off : (view t.mem).read64 (c.frame+48) = word (offset c.a.q))
    (pos : (view t.mem).read64 (c.frame+64) = StreamNew.conn c.a.q.stream)
    (wire : (view t.mem).read64 (c.frame+72) = c.a.q.stream.wire)
    (flags : (view t.mem).read64 (c.frame+80) = c.a.q.stream.flags) :
    ∃ u, CreateRun rights c t u ∧ At c s u (c.base+250) ∧
      createState c c.a.q.stream (preparedState c.a (view s.mem)) (project c.a (view u.mem)) ∧
      ReadOnly c.a (view u.mem) ∧ (view u.mem).read64 (c.frame+48) = word (offset c.a.q) ∧
      (view u.mem).read64 (c.frame+88) = StreamNew.slot c.a.q.stream := by
  obtain ⟨entry,inside⟩ := env t h.frame h.live site prev pos wire flags
  obtain ⟨_,_,bound,_⟩ := StreamNew.X86_64.equal.termination _ _ _ _ entry
  have sep : disjoint c.a.state c.a.q.stream.extent (c.frame+88) 8 := by
    rw [extent]
    exact fun y hy hz => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hz) (Args.writesData (.inl hy))

  obtain ⟨u,run,abi,_,mem,foot⟩ := StreamNew.X86_64.verified entry
  obtain ⟨regs,pc,stack,live⟩ := abi
  have change (x : Word) (hx : ¬c.createArea x) :
      (view u.mem).read8 x = (view t.mem).read8 x := foot _ (fun k => hx (inside _ k))
  have frame : Same c s u.mem :=
    fun x hx => (foot _ (fun k => hx (createOwned e (inside _ k)))).trans (h.frame x hx)
  have same : kept u = kept t := by
    obtain ⟨bx,bp,r12,r13,r14,r15,fs,gs,xm,mx,mm⟩ := regs
    simp only [kept,ScoreMeshLeave.X86_64.saved,bx,bp,r12,r13,r14,r15,fs,gs,xm,mx,mm]
  have sp : u.regs.rsp = c.frame := by rw [stack,site.stack];bv_omega

  have keepLocal (j : Nat) (slot : c.localWord (c.frame+word j)) (fit : j < 64) :
      (view u.mem).read64 (c.frame+word j) = (view t.mem).read64 (c.frame+word j) := by
    apply Unchanged.whole
    intro y hy
    apply change
    rintro (hn|hw|hout)
    · exact e.splitStack y (hy.slice (by omega)) hn
    · exact e.stackApart y (e.slot _ slot y hy) (Args.writesData (.inl hw))
    · exact separateOffsets (i:=j) (j:=88) (m:=8) (n:=8) c.frame
        (by omega) (by decide) (.inl (by omega)) y hy hout
  have saved : Slots c s (view u.mem) := by
    apply h.saved.retain
    intro j lo hi a
    exact keepLocal j ⟨j,lo,by omega,a,rfl⟩ (by omega)
  have arg : Unchanged (view t.mem) (view u.mem) c.a.input 24 := by
    intro x hx
    have data := Args.data_of (a:=c.a) (p:=c.a.input) (n:=24) (by simp [Args.buffers]) hx
    apply change
    rintro (hn|hw|hout)
    · exact e.stackApart x (nestedStack hn) data
    · exact e.geometry.apart x hw hx
    · exact e.stackApart x (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hout) data
  have readOnly : ReadOnly c.a (view u.mem) :=
    ⟨(Unchanged.whole (fun x hx => arg x (hx.within (by decide)))).trans input.selected,
     (arg.part (i:=8) (k:=8) (by decide)).whole.trans input.header,
     (arg.part (i:=16) (k:=8) (by decide)).whole.trans input.length⟩
  refine ⟨u,⟨entry,site,run,bound⟩,⟨⟨live,frame,same.trans h.keep,saved⟩,pc.trans site.link,sp⟩,⟨t,prev,site,pos,wire,flags,?_⟩,
    readOnly,(keepLocal 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans off,?_⟩
  · rw [mem]
    all_goals rfl
  · rw [mem]
    unfold StreamNew.X86_64.result
    rw [show StreamNew.X86_64.ptr t = c.a.state from site.state,show StreamNew.X86_64.out t = c.frame+88 from site.output]
    exact createdSlot view poke writeView _ valid _ _ sep _

end Libp2p.MplexFrame.X86_64
