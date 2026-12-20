import Proofs.MplexFrameARM64Setup
import Models.MplexFrameARM64Create
import Proofs.StreamNewARM64Equal
import Proofs.MplexFrameSlot

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem createOwned (e : Boundary c s) {x : Word} (hx : c.createArea x) : c.owned x := by
  rcases hx with h|h|h
  · exact .inl (nestedStack h)
  · exact .inr (.inl h)
  · exact .inl (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ h)

theorem invokeCreate (e : Boundary c s) (env : CreateEnvironment c s)
    (valid : StreamNew.Valid c.a.q.stream) (extent : c.a.q.stream.extent = c.a.extent)
    (h : Held c s t) (site : CreateSite c t)
    (prev : preparedState c.a s.mem (project c.a t.mem))
    (input : ReadOnly c.a t.mem)
    (off : t.mem.read64 (c.frame+48) = word (offset c.a.q))
    (pos : t.mem.read64 (c.frame+64) = StreamNew.conn c.a.q.stream)
    (wire : t.mem.read64 (c.frame+72) = c.a.q.stream.wire)
    (flags : t.mem.read64 (c.frame+80) = c.a.q.stream.flags) :
    ∃ u, CreateRun c t u ∧ At c s u (c.base+208) ∧
      createState c c.a.q.stream (preparedState c.a s.mem) (project c.a u.mem) ∧
      ReadOnly c.a u.mem ∧ u.mem.read64 (c.frame+48) = word (offset c.a.q) ∧
      u.mem.read64 (c.frame+88) = StreamNew.slot c.a.q.stream := by
  obtain ⟨entry,inside⟩ := env t h.frame h.live site prev pos wire flags
  obtain ⟨_,_,bound,_⟩ := StreamNew.ARM64.equal.termination _ _ _ entry
  have sep : disjoint c.a.state c.a.q.stream.extent (c.frame+88) 8 := by
    rw [extent]
    exact fun y hy hz => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hz) (Args.writesData (.inl hy))

  obtain ⟨u,run,abi,_,mem,foot⟩ := StreamNew.ARM64.verified entry
  obtain ⟨pc,eq,regs⟩ := abi
  have outside (x : Word) (hx : ¬c.createArea x) : u.mem.cells x = t.mem.cells x :=
    foot.2 _ (fun inner => hx (inside _ inner))
  have change (x : Word) (hx : ¬c.createArea x) : u.mem.read8 x = t.mem.read8 x := by
    simp only [Memory.read8,outside x hx]
  have frame : Same c s u.mem := by
    obtain ⟨a,_,d,ma⟩ := StreamNew.ARM64.lookup entry
    obtain ⟨b,_,live,keep,args⟩ := StreamNew.ARM64.selectSlot entry d ma
    obtain ⟨_,w,_,_,_,done,delta⟩ := StreamNew.ARM64.finish entry live keep args
    have st := StreamNew.ARM64.allChanges delta
    refine ⟨fun x hx => (outside x (fun h => hx (createOwned e h))).trans (h.frame.cells x hx),?_,?_⟩
    · intro a n ok
      rw [mem,←done]
      exact st.2.1 a n (h.frame.read a n ok)
    · intro a n ok
      rw [Memory.canWrite,allPerm_congr foot.1]
      exact h.frame.write a n ok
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

  have keepLocal (j : Nat) (slot : c.localWord (c.frame+word j)) (fit : j < 64) :
      u.mem.read64 (c.frame+word j) = t.mem.read64 (c.frame+word j) := by
    apply Unchanged.whole
    intro y hy
    apply change
    rintro (hn|hw|hout)
    · exact e.splitStack y (hy.slice (by omega)) hn
    · exact e.stackApart y (e.slot _ slot y hy) (Args.writesData (.inl hw))
    · exact separateOffsets (i:=j) (j:=88) (m:=8) (n:=8) c.frame
        (by omega) (by decide) (.inl (by omega)) y hy hout
  have saved : Slots c s u.mem := by
    apply h.saved.retain
    intro j lo hi a
    exact keepLocal j ⟨j,lo,by omega,a,rfl⟩ (by omega)
  have arg : Unchanged t.mem u.mem c.a.input 24 := by
    intro x hx
    have data := Args.data_of (a:=c.a) (p:=c.a.input) (n:=24) (by simp [Args.buffers]) hx
    apply change
    rintro (hn|hw|hout)
    · exact e.stackApart x (nestedStack hn) data
    · exact e.geometry.apart x hw hx
    · exact e.stackApart x (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ _ hout) data
  have readOnly : ReadOnly c.a u.mem :=
    ⟨(Unchanged.whole (fun x hx => arg x (hx.within (by decide)))).trans input.selected,
     (arg.part (i:=8) (k:=8) (by decide)).whole.trans input.header,
     (arg.part (i:=16) (k:=8) (by decide)).whole.trans input.length⟩
  refine ⟨u,⟨entry,site,run,bound⟩,⟨⟨live.trans h.live,frame,keep,saved⟩,pc.trans site.link,sp.trans site.stack⟩,⟨t,prev,site,pos,wire,flags,?_⟩,
    readOnly,(keepLocal 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans off,?_⟩
  · rw [mem]
    all_goals rfl
  · rw [mem]
    unfold StreamNew.ARM64.result
    rw [show StreamNew.ARM64.ptr t = c.a.state from site.state,show StreamNew.ARM64.out t = c.frame+88 from site.output]
    exact createdSlot id Memory.write64 (fun _ _ _ => rfl) _ valid _ _ sep _

end Libp2p.MplexFrame.ARM64
