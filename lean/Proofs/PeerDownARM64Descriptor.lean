import Proofs.PeerDownBytes
import Proofs.PeerDownARM64Transport
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem recordFrame (e : Boundary c s) (room : ShellEvent.Fits c.a.q.action)
    (mem : u.mem = (poke (poke t.mem (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length))) :
    Stable c.a.actionBytes t.mem u.mem := by
  rw [mem]
  have d0 := unchanged t.mem c.a.actionBytes
  have d1 := d0.word (p:=c.a.record+16) (v:=handle c.a.q) (fun b hit =>
    e.geometry.actionFields (c.a.record+16) ⟨room,.inl rfl⟩ b ⟨hit.choose.val,hit.choose.isLt,hit.choose_spec⟩)
  have d2 := d1.word (p:=c.a.record+24) (v:=word c.a.q.id.length) (fun b hit =>
    e.geometry.actionFields (c.a.record+24) ⟨room,.inr rfl⟩ b ⟨hit.choose.val,hit.choose.isLt,hit.choose_spec⟩)
  exact d2

theorem originalId (e : Boundary c s) (d : Stable (staged c) s.mem t.mem) :
    Identity c.a (t.mem.read8) := by
  intro i hi
  refine Eq.trans ?_ (e.identity i hi)
  simp only [Memory.read8]
  rw [d.2.2.2 _ ?_]
  have hn := e.geometry.idFits
  have part : covers c.a.peer 184 (c.a.source+word i) :=
    ⟨24 + i,by omega,by rw [Args.source,GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩
  have zone := e.geometry.peerLayout _ part
  rintro ((stack|edit)|action)
  · exact (e.stackApart _ stack).1 zone.1
  · exact zone.2.1 edit
  · exact e.geometry.separate _ zone.1 action

theorem jobRead (ptrAt : ptr t = c.work)
    (h : Descriptor c.a (peek t.mem) c.work) :
    Copy.ARM64.readJob t = jobWords c.a := by
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := h
  change t.readReg64 .x0 = c.work at ptrAt
  simp only [peek] at w0 w1 w2 w3 w4 w5
  simp only [Copy.ARM64.readJob,Copy.ARM64.descriptorWord,ptrAt,show c.work + (0 : Word) = c.work by simp,
    w0,w1,w2,w3,w4,w5,jobWords]

end Libp2p.PeerDown.ARM64
