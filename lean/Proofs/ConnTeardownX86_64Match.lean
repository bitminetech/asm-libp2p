import Requirements.ConnTeardownX86_64Pairs
import Proofs.ConnTeardownX86_64Unique

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Cpu}

theorem KillRun.pair {w : StreamKill.Request} (x : KillRun rights c w s t) (y : KillRun rights c w f g) :
    KillPair rights c w (s,t) (f,g) := by
  have claim : StreamKill.X86_64.PublicTraceClaim := StreamKill.X86_64.equal.publicTrace
  obtain ⟨a,b,records,ra,rb,enter,leave,tx,ty⟩ := claim _ _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.stack.trans y.site.stack.symm) (x.site.actions.trans y.site.actions.symm)
  have term : StreamKill.X86_64.TerminationClaim := StreamKill.X86_64.equal.termination
  obtain ⟨_,_,detX,_⟩ := term _ _ _ _ x.entry
  obtain ⟨_,_,detY,_⟩ := term _ _ _ _ y.entry
  have ex := (detX _ ra).trans (detX _ x.ran).symm
  have ey := (detY _ rb).trans (detY _ y.ran).symm
  subst a b
  exact ⟨enter,leave,records,tx,ty⟩

theorem RestartRun.pair (x : RestartRun rights c s t) (y : RestartRun rights c f g) :
    UpPair rights c (s,t) (f,g) := by
  have claim : GossipPeerUp.X86_64.PublicTraceClaim := GossipPeerUp.X86_64.equal.publicTrace
  obtain ⟨a,b,ra,rb,matched⟩ := claim _ _ _ _ _ c.a.q.up.stream.offer.bytes x.entry rfl y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.stack.trans y.site.stack.symm)
  have term : GossipPeerUp.X86_64.TerminationClaim := GossipPeerUp.X86_64.equal.termination
  obtain ⟨_,_,detX,_⟩ := term _ _ _ _ x.entry
  obtain ⟨_,_,detY,_⟩ := term _ _ _ _ y.entry
  have ex := (detX _ ra).trans (detX _ x.ran).symm
  have ey := (detY _ rb).trans (detY _ y.ran).symm
  subst a b
  exact matched

theorem DepartRun.pair (x : DepartRun rights c s t) (y : DepartRun rights c f g) :
    DownPair rights c (s,t) (f,g) := by
  have claim : PeerDown.X86_64.PublicTraceClaim := PeerDown.X86_64.equal.publicTrace
  obtain ⟨xs,plan,d,e,a,b,xa,yb,matched⟩ := claim _ _ _ _ x.entry y.entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,detX⟩ := PeerDown.X86_64.verified x.entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,detY⟩ := PeerDown.X86_64.verified y.entry
  obtain ⟨_,_,_,rx,_⟩ := x.run
  obtain ⟨_,_,_,ry,_⟩ := y.run
  have ex := (detX _ _ _ _ xa).trans (detX _ _ _ _ rx).symm
  have ey := (detY _ _ _ _ yb).trans (detY _ _ _ _ ry).symm
  subst a b
  exact ⟨xs,plan,d,e,xa,yb,matched⟩

theorem SearchRun.pair (x : SearchRun rights c s t) (y : SearchRun rights c f g) :
    SearchPair rights c (s,t) (f,g) := by
  have claim : PeerOther.X86_64.PublicTraceClaim := PeerOther.X86_64.equal.publicTrace
  obtain ⟨_,_,_,_,same⟩ := claim _ _ _ _ _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.output.trans y.site.output.symm) (x.site.stack.trans y.site.stack.symm)
    (by rw [x.site.request,y.site.request]; exact (readView _ _).trans (x.key.trans (y.key.symm.trans (readView _ _).symm)))
  exact same

theorem ActionRun.pair (x : ActionRun rights c s t) (y : ActionRun rights c f g) :
    ActionPair rights c (s,t) (f,g) := by
  have claim : ActionReserve.X86_64.PublicTraceClaim := ActionReserve.X86_64.equal.publicTrace
  obtain ⟨_,_,_,_,same⟩ := claim _ _ _ _ _ _ x.entry y.entry ⟨rfl,rfl,rfl,rfl⟩
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.stack.trans y.site.stack.symm)
  exact same

theorem FreeRun.pair (x : FreeRun rights c s t) (y : FreeRun rights c f g) :
    FreePair rights c (s,t) (f,g) := by
  have claim : HeapFree.X86_64.PublicTraceClaim := HeapFree.X86_64.equal.publicTrace
  obtain ⟨_,_,_,_,same⟩ := claim _ _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.stack.trans y.site.stack.symm)
  exact same


end Libp2p.ConnTeardown.X86_64
