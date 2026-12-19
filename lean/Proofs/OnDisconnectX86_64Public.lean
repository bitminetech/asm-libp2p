import Proofs.OnDisconnectX86_64Unique
import Requirements.OnDisconnectX86_64Pairs

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Cpu}

theorem SearchRun.pair (x : SearchRun c s t) (y : SearchRun c f g) :
    SearchPair c s f := by
  have pub : Peer.X86_64.PublicTraceClaim := Peer.X86_64.equal.publicTrace
  have hx : s.mem.readSize .q c.a.input = c.a.q.handle := x.input.handle
  have hy : f.mem.readSize .q c.a.input = c.a.q.handle := y.input.handle
  refine (pub _ _ _ _ _ x.entry y.entry (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.output.trans y.site.output.symm) (x.site.stack.trans y.site.stack.symm) (by
    simp only [Slot.X86_64.header,Slot.X86_64.handle,Slot.X86_64.headerAt,Peer.X86_64.traceState,x.site.request,y.site.request]
    exact hx.trans hy.symm) ?_).choose_spec.choose_spec.2.2
  simp only [Slot.X86_64.header,Slot.X86_64.handle,Slot.X86_64.headerAt,Peer.X86_64.traceState,x.site.request,y.site.request,x.site.state,y.site.state]
  rw [hx,hy]
  intro fit
  exact (x.input.candidate fit).trans (y.input.candidate fit).symm

theorem OtherRun.pair {r : Round} (x : OtherRun rights c r s t) (y : OtherRun rights c r f g) :
    OtherPair rights c r s f := by
  have claim : PeerOther.X86_64.PublicTraceClaim := PeerOther.X86_64.equal.publicTrace
  obtain ⟨_,_,_,_,same⟩ := claim _ _ _ _ _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.output.trans y.site.output.symm) (x.site.stack.trans y.site.stack.symm)
    (by rw [x.site.request,y.site.request]; exact (readView _ _).trans (x.key.trans (y.key.symm.trans (readView _ _).symm)))
  exact same


theorem Iteration.pair {r : Round} {last : Bool} {a b : Record}
    (x : Iteration rights c r last s a t) (y : Iteration rights c r last f b g) :
    RoundPair rights c r a b := by
  obtain ⟨_,_,_,_,m,_,l,_⟩ := x
  obtain ⟨_,_,_,_,n,_,k,_⟩ := y
  exact ⟨m.pair n,l.ran.pair k.ran⟩

theorem loopPair {rs : List Round} {a b : List Record}
    (x : Loop rights c rs s a t) (y : Loop rights c rs f b g) : Pairs rights c rs a b := by
  induction rs generalizing a b s f with
  | nil =>
    cases a with
    | nil => simp [Loop] at x
    | cons w ws =>
      cases ws with
      | cons => simp [Loop] at x
      | nil =>
        cases b with
        | nil => simp [Loop] at y
        | cons z zs =>
          cases zs with
          | cons => simp [Loop] at y
          | nil =>
            rw [Loop] at x y
            rw [Pairs]
            exact x.pair y
  | cons r rs ih =>
    cases a with
    | nil => simp [Loop] at x
    | cons w ws =>
      cases b with
      | nil => simp [Loop] at y
      | cons z zs =>
        rw [Loop] at x y
        obtain ⟨_,l,ls⟩ := x
        obtain ⟨_,m,ms⟩ := y
        rw [Pairs]
        exact ⟨l.pair m,ih ls ms⟩

theorem Execution.pair {a b : Report} (x : Execution rights c s a t) (y : Execution rights c f b g) :
    SameTrace rights c a b := by

  obtain ⟨_,_,_,_,l,_,a1,_⟩ := x
  obtain ⟨_,_,_,_,m,_,b1,_⟩ := y
  refine ⟨l.pair m,?_⟩
  unfold Body at a1 b1
  split <;> rename_i cond
  · rw [if_pos cond] at a1 b1
    exact ⟨a1.1,b1.1⟩
  · rw [if_neg cond] at a1 b1
    obtain ⟨_,_,r⟩ := a1
    obtain ⟨_,_,s⟩ := b1
    exact loopPair r s

theorem publicTrace : PublicTraceClaim := by
  intro rights c s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.OnDisconnect.X86_64
