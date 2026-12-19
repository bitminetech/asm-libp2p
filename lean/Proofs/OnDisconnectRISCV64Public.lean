import Proofs.OnDisconnectRISCV64Unique
import Requirements.OnDisconnectRISCV64Pairs
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Machine}

theorem SearchRun.pair (x : SearchRun c p s t) (y : SearchRun c p f g) :
    SearchPair c p s f := by
  have pub : Peer.RISCV64.PublicTraceClaim := Peer.RISCV64.equal.publicTrace
  have hx : loadWord p s c.a.input = c.a.q.handle := x.input.handle
  have hy : loadWord p f c.a.input = c.a.q.handle := y.input.handle
  refine (pub _ _ _ _ _ x.entry y.entry  (by
    simp only [Slot.RISCV64.Call.header,Slot.RISCV64.Call.handle,Slot.RISCV64.Call.headerAt,Slot.RISCV64.word,Peer.RISCV64.leafCall,Call.peerSearch,x.site.request,y.site.request]
    exact hx.trans hy.symm) ?_).choose_spec.choose_spec.2.2
  simp only [Slot.RISCV64.Call.header,Slot.RISCV64.Call.handle,Slot.RISCV64.Call.headerAt,Slot.RISCV64.word,Peer.RISCV64.leafCall,Call.peerSearch]
  change Slot.low32 (loadWord p s c.a.input) < Slot.countWord (Peer.slotTable c.a.q.peers) → loadWord p s (c.a.state + Slot.offsetWord (Peer.slotTable c.a.q.peers) (loadWord p s c.a.input)) = loadWord p f (c.a.state + Slot.offsetWord (Peer.slotTable c.a.q.peers) (loadWord p f c.a.input))
  rw [hx,hy]
  intro fit
  exact (x.input.candidate fit).trans (y.input.candidate fit).symm

theorem OtherRun.pair {r : Round} (x : OtherRun c p r s t) (y : OtherRun c p r f g) :
    OtherPair c p r s f := by
  have claim : PeerOther.RISCV64.PublicTraceClaim := PeerOther.RISCV64.equal.publicTrace
  obtain ⟨_,_,_,_,same⟩ := claim _ _ _ _ _ _ _ _ _ _ _ _ x.entry y.entry
    ((readView _ _ _).trans (x.key.trans (y.key.symm.trans (readView _ _ _).symm)))
  exact same


theorem Iteration.pair {r : Round} {last : Bool} {a b : Record}
    (x : Iteration c p r last s a t) (y : Iteration c p r last f b g) :
    RoundPair c p r a b := by
  obtain ⟨_,_,_,_,m,_,l,_⟩ := x
  obtain ⟨_,_,_,_,n,_,k,_⟩ := y
  exact ⟨m.pair n,l.ran.pair k.ran⟩

theorem loopPair {rs : List Round} {a b : List Record}
    (x : Loop c p rs s a t) (y : Loop c p rs f b g) : Pairs c p rs a b := by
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

theorem Execution.pair {a b : Report} (x : Execution c p s a t) (y : Execution c p f b g) :
    SameTrace c p a b := by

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
  intro c p s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.OnDisconnect.RISCV64
