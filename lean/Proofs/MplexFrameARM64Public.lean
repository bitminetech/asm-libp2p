import Proofs.MplexFrameARM64Unique
import Requirements.MplexFrameARM64Pairs

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : State}

theorem layoutRows (xs : List MuxFind.Entry) : MuxFind.PublicRows xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨rfl,rfl,rfl⟩ ih

theorem Piece.pair {k : Stage} {a b : Nested}
    (x : Piece c s t a k) (y : Piece c f g b k) :
    Pair c (s,t,a) (f,g,b) k := by
  cases k with
  | code => exact ⟨x.2,y.2⟩
  | fail =>
    obtain ⟨a',ha,one⟩ := x
    obtain ⟨b',hb,two⟩ := y
    exact ⟨a',b',ha,hb,one.ran.pair two.ran⟩
  | find =>
    have l := x.2
    have r := y.2
    obtain ⟨_,_,_,_,eq⟩ := MuxFind.ARM64.equal.publicTrace _ _ _ _ _ l.entry r.entry ⟨rfl,rfl,rfl,layoutRows _⟩
      (l.site.state.trans r.site.state.symm)
      (l.site.request.trans r.site.request.symm)
      (l.site.output.trans r.site.output.symm)
    exact eq
  | resolve =>
    have l := x.2
    have r := y.2
    obtain ⟨_,_,_,_,eq⟩ := StreamIndex.ARM64.equal.publicTrace _ _ _ l.entry r.entry
      (l.site.state.trans r.site.state.symm)
      (l.site.request.trans r.site.request.symm)
      (l.site.link.trans r.site.link.symm)
      (l.site.output.trans r.site.output.symm)
    exact eq
  | reset =>
    have l := x.2
    have r := y.2
    obtain ⟨_,_,_,_,eq⟩ := MuxRst.ARM64.equal.publicTrace _ _ _ _ _ _ l.entry r.entry
      (l.site.state.trans r.site.state.symm)
      (l.site.request.trans r.site.request.symm)
    exact eq
  | create =>
    have l := x.2
    have r := y.2
    obtain ⟨_,_,_,_,eq⟩ := StreamNew.ARM64.equal.publicTrace _ _ _ _ _ l.entry r.entry ⟨rfl,rfl,rfl⟩ rfl rfl rfl
      (l.site.state.trans r.site.state.symm)
      (l.site.request.trans r.site.request.symm)
      (l.site.output.trans r.site.output.symm)
      (l.site.stack.trans r.site.stack.symm)
    exact eq
  | closeFrame =>
    have l := x.2
    have r := y.2
    obtain ⟨a,b,records,la,rb,pre,post,ta,tb⟩ := MuxEndFrame.ARM64.equal.publicTrace _ _ _ _ l.entry r.entry
      (l.site.state.trans r.site.state.symm)
      (l.site.request.trans r.site.request.symm)
      (l.site.stack.trans r.site.stack.symm)
      (l.site.actions.trans r.site.actions.symm)
    obtain ⟨_,_,dl,_⟩ := MuxEndFrame.ARM64.equal.termination _ _ _ l.entry
    obtain ⟨_,_,dr,_⟩ := MuxEndFrame.ARM64.equal.termination _ _ _ r.entry
    have le := (dl _ la).trans (dl _ l.ran).symm
    have re := (dr _ rb).trans (dr _ r.ran).symm
    rw [le] at ta
    rw [re] at tb
    exact ⟨pre,post,records,ta,tb⟩

theorem Path.pair {ks : List Stage} {a b : Report}
    (x : Path c s ks a t) (y : Path c f ks b g) : Pairs c ks a b := by
  induction x generalizing f g b with
  | done => cases y;exact True.intro
  | next p _ ih =>
    cases y with
    | next q rest => exact ⟨p.pair q,ih rest⟩

theorem publicTrace : PublicTraceClaim := by
  intro c s t a b
  obtain ⟨xs,u,left,_⟩ := verified a
  obtain ⟨ys,v,right,_⟩ := verified b
  exact ⟨xs,ys,u,v,left,right,Path.pair left right⟩

end Libp2p.MplexFrame.ARM64
