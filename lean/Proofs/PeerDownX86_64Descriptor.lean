import Proofs.PeerDownBytes
import Proofs.PeerDownX86_64Transport
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem recordFrame (e : Boundary rights c s) (room : ShellEvent.Fits c.a.q.action)
    (mem : u.mem = (poke (poke t.mem (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length))) :
    Stable c.a.actionBytes t.mem u.mem := by
  rw [mem]
  have d0 := unchanged t.mem c.a.actionBytes
  have d1 := d0.word (p:=c.a.record+16) (v:=handle c.a.q) (fun b hit =>
    e.geometry.actionFields (c.a.record+16) ⟨room,.inl rfl⟩ b hit)
  have d2 := d1.word (p:=c.a.record+24) (v:=word c.a.q.id.length) (fun b hit =>
    e.geometry.actionFields (c.a.record+24) ⟨room,.inr rfl⟩ b hit)
  exact d2

theorem originalId (e : Boundary rights c s) (d : Stable (staged c) s.mem t.mem) :
    Identity c.a (t.mem.read) := by
  intro i hi
  refine Eq.trans ?_ (e.identity i hi)
  apply d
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
    Copy.X86_64.readJob t = jobWords c.a := by
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := h
  change t.regs.rdi = c.work at ptrAt
  simp only [peek,read] at w0 w1 w2 w3 w4 w5
  simp only [Copy.X86_64.readJob,ptrAt,show c.work + (0 : Word) = c.work by simp,
    w0,w1,w2,w3,w4,w5,jobWords]

end Libp2p.PeerDown.X86_64
