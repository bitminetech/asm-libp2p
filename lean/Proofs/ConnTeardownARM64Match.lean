import Requirements.ConnTeardownARM64Pairs
import Proofs.ConnTeardownARM64Unique

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : State}

theorem KillRun.pair {w : StreamKill.Request} (x : KillRun c w s t) (y : KillRun c w f g) :
    KillPair c w (s,t) (f,g) := by
  have claim : StreamKill.ARM64.PublicTraceClaim := StreamKill.ARM64.equal.publicTrace
  obtain ⟨a,b,records,ra,rb,enter,leave,tx,ty⟩ := claim _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.stack.trans y.site.stack.symm) (x.site.actions.trans y.site.actions.symm)
  have term : StreamKill.ARM64.TerminationClaim := StreamKill.ARM64.equal.termination
  obtain ⟨_,_,detX,_⟩ := term _ _ _ x.entry
  obtain ⟨_,_,detY,_⟩ := term _ _ _ y.entry
  have ex := (detX _ ra).trans (detX _ x.ran).symm
  have ey := (detY _ rb).trans (detY _ y.ran).symm
  subst a b
  exact ⟨enter,leave,records,tx,ty⟩

theorem RestartRun.pair (x : RestartRun c s t) (y : RestartRun c f g) :
    UpPair c (s,t) (f,g) := by
  have claim : GossipPeerUp.ARM64.PublicTraceClaim := GossipPeerUp.ARM64.equal.publicTrace
  obtain ⟨a,b,ra,rb,matched⟩ := claim _ _ _ _ c.a.q.up.stream.offer.bytes x.entry rfl y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.stack.trans y.site.stack.symm)
  have term : GossipPeerUp.ARM64.TerminationClaim := GossipPeerUp.ARM64.equal.termination
  obtain ⟨_,_,detX,_⟩ := term _ _ _ x.entry
  obtain ⟨_,_,detY,_⟩ := term _ _ _ y.entry
  have ex := (detX _ ra).trans (detX _ x.ran).symm
  have ey := (detY _ rb).trans (detY _ y.ran).symm
  subst a b
  exact matched

theorem DepartRun.pair (x : DepartRun c s t) (y : DepartRun c f g) :
    DownPair c (s,t) (f,g) := by
  have claim : PeerDown.ARM64.PublicTraceClaim := PeerDown.ARM64.equal.publicTrace
  obtain ⟨xs,plan,d,e,a,b,xa,yb,matched⟩ := claim _ _ _ x.entry y.entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,detX⟩ := PeerDown.ARM64.verified x.entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,detY⟩ := PeerDown.ARM64.verified y.entry
  obtain ⟨_,_,_,rx,_⟩ := x.run
  obtain ⟨_,_,_,ry,_⟩ := y.run
  have ex := (detX _ _ _ _ xa).trans (detX _ _ _ _ rx).symm
  have ey := (detY _ _ _ _ yb).trans (detY _ _ _ _ ry).symm
  subst a b
  exact ⟨xs,plan,d,e,xa,yb,matched⟩

theorem SearchRun.pair (x : SearchRun c s t) (y : SearchRun c f g) :
    SearchPair c (s,t) (f,g) := by
  have claim : PeerOther.ARM64.PublicTraceClaim := PeerOther.ARM64.equal.publicTrace
  obtain ⟨_,_,_,_,same⟩ := claim _ _ _ _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.output.trans y.site.output.symm)
    (by rw [x.site.request,y.site.request]; exact x.key.trans y.key.symm)
  exact same

theorem ActionRun.pair (x : ActionRun c s t) (y : ActionRun c f g) :
    ActionPair c (s,t) (f,g) := by
  have claim : ActionReserve.ARM64.PublicTraceClaim := ActionReserve.ARM64.equal.publicTrace
  obtain ⟨_,_,_,_,same⟩ := claim _ _ _ _ _ x.entry y.entry ⟨rfl,rfl,rfl,rfl⟩
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm)
  exact same

theorem FreeRun.pair (x : FreeRun c s t) (y : FreeRun c f g) :
    FreePair c (s,t) (f,g) := by
  have claim : HeapFree.ARM64.PublicTraceClaim := HeapFree.ARM64.equal.publicTrace
  obtain ⟨_,_,_,_,same⟩ := claim _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm)
  exact same


end Libp2p.ConnTeardown.ARM64
