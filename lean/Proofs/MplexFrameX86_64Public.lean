import Proofs.MplexFrameX86_64Unique
import Requirements.MplexFrameX86_64Pairs

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Cpu}

theorem layoutRows (xs : List MuxFind.Entry) : MuxFind.PublicRows xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨rfl,rfl,rfl⟩ ih

theorem Piece.pair {k : Stage} {a b : Nested}
    (x : Piece rights c s t a k) (y : Piece rights c f g b k) :
    Pair rights c (s,t,a) (f,g,b) k := by
  cases k with
  | code => exact ⟨x.2,y.2⟩
  | fail =>
    obtain ⟨a',ha,one⟩ := x
    obtain ⟨b',hb,two⟩ := y
    exact ⟨a',b',ha,hb,one.ran.pair two.ran⟩
  | find =>
    have l := x.2
    have r := y.2
    obtain ⟨_,_,_,_,eq⟩ := MuxFind.X86_64.equal.publicTrace _ _ _ _ _ _ l.entry r.entry ⟨rfl,rfl,rfl,layoutRows _⟩
      (l.site.state.trans r.site.state.symm)
      (l.site.request.trans r.site.request.symm)
      (l.site.output.trans r.site.output.symm)
      (l.site.stack.trans r.site.stack.symm)
    exact eq
  | resolve =>
    have l := x.2
    have r := y.2
    obtain ⟨_,_,_,_,eq⟩ := StreamIndex.X86_64.equal.publicTrace _ _ _ l.entry r.entry
      (l.site.state.trans r.site.state.symm)
      (l.site.request.trans r.site.request.symm)
      (l.site.stack.trans r.site.stack.symm)
      (l.site.link.trans r.site.link.symm)
      (l.site.output.trans r.site.output.symm)
    exact eq
  | reset =>
    have l := x.2
    have r := y.2
    obtain ⟨_,_,_,_,eq⟩ := MuxRst.X86_64.equal.publicTrace _ _ _ _ _ _ l.entry r.entry
      (l.site.state.trans r.site.state.symm)
      (l.site.request.trans r.site.request.symm)
      (l.site.stack.trans r.site.stack.symm)
    exact eq
  | create =>
    have l := x.2
    have r := y.2
    obtain ⟨_,_,_,_,eq⟩ := StreamNew.X86_64.equal.publicTrace _ _ _ _ _ _ l.entry r.entry ⟨rfl,rfl,rfl⟩ rfl rfl rfl
      (l.site.state.trans r.site.state.symm)
      (l.site.request.trans r.site.request.symm)
      (l.site.output.trans r.site.output.symm)
      (l.site.stack.trans r.site.stack.symm)
    exact eq
  | closeFrame =>
    have l := x.2
    have r := y.2
    obtain ⟨a,b,records,la,rb,pre,post,ta,tb⟩ := MuxEndFrame.X86_64.equal.publicTrace _ _ _ _ _ l.entry r.entry
      (l.site.state.trans r.site.state.symm)
      (l.site.request.trans r.site.request.symm)
      (l.site.stack.trans r.site.stack.symm)
      (l.site.actions.trans r.site.actions.symm)
    obtain ⟨_,_,dl,_⟩ := MuxEndFrame.X86_64.equal.termination _ _ _ _ l.entry
    obtain ⟨_,_,dr,_⟩ := MuxEndFrame.X86_64.equal.termination _ _ _ _ r.entry
    have le := (dl _ la).trans (dl _ l.ran).symm
    have re := (dr _ rb).trans (dr _ r.ran).symm
    rw [le] at ta
    rw [re] at tb
    exact ⟨pre,post,records,ta,tb⟩

theorem Path.pair {ks : List Stage} {a b : Report}
    (x : Path rights c s ks a t) (y : Path rights c f ks b g) : Pairs rights c ks a b := by
  induction x generalizing f g b with
  | done => cases y;exact True.intro
  | next p _ ih =>
    cases y with
    | next q rest => exact ⟨p.pair q,ih rest⟩

theorem publicTrace : PublicTraceClaim := by
  intro rights c s t a b
  obtain ⟨xs,u,left,_⟩ := verified a
  obtain ⟨ys,v,right,_⟩ := verified b
  exact ⟨xs,ys,u,v,left,right,Path.pair left right⟩

end Libp2p.MplexFrame.X86_64
