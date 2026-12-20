import Proofs.RpcSubARM64Compare
import Models.RpcSubARM64Notify
import Proofs.RpcSubARM64Byte
import Proofs.PeerTopicARM64Equal
import Proofs.RpcSubNotification

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem notifyCall (e : Boundary c s) (env : NotifyEnvironment c s)
    (h : Held c s t) (site : NotifySite c t) (valid : PeerTopic.Valid (notification c.a.q f))
    (data : PeerTopic.Inputs t.mem.read64 c.a.actions (c.frame+176) (c.frame+48) (notification c.a.q f))
    (bytes : ∀ j < (notification c.a.q f).n, t.mem.read8 (c.frame+208+word j) =
      (notification c.a.q f).payload j) :
    ∃ u, NotifyRun c f t u ∧ At c s u (c.base+632) ∧
      u.readReg64 .x0 = PeerTopic.status (notification c.a.q f) ∧
      u.mem = PeerTopic.reference Arm64.Memory.write8 Arm64.Memory.write64 c.a.actions (notification c.a.q f) t.mem := by
  have entry := env f valid t h.frame h.live site data bytes
  obtain ⟨u,run,abi,status,raw,_⟩ := PeerTopic.ARM64.verified entry
  have changed : (Same c s) (PeerTopic.reference Memory.write8 Memory.write64 c.a.actions (notification c.a.q f) t.mem) := by
    refine eventFrame _ _ _ valid ?_ ?_ _ h.frame
    · exact fun _ hm _ hx b => Same.single hm (.inr (.inr hx)) b
    · exact fun _ hm _ hx w => Same.writeAt e hm (.inr (fun y hy => .inr (hx y hy))) w
  unfold PeerTopic.ARM64.result at raw
  change u.mem = PeerTopic.reference Memory.write8 Memory.write64 (t.readReg64 .x0) (notification c.a.q f) t.mem at raw
  rw [site.state] at raw
  have frame : Same c s u.mem := by rw [raw];exact changed
  have memory : u.mem = PeerTopic.reference Arm64.Memory.write8 Arm64.Memory.write64 c.a.actions (notification c.a.q f) t.mem := by
    rw [raw]
  have beyond : Beyond c t.mem u.mem := by
    rw [memory]
    exact fun x away => eventOutside valid c.a.actions _ x (fun k => away (.inr (.inr k)))
  have saved := Slots.keep e h.saved beyond

  obtain ⟨pc,same,regs⟩ := abi
  have live : u.status = .Running := (congrArg State.status same).trans h.live
  have sp : u.sp = c.frame := (congrArg State.sp same).trans site.stack
  have control : retained u = retained t := by
    unfold retained ScoreMeshLeave.ARM64.retained
    rw [same]
  have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs same : (ambient u).vregs = (ambient t).vregs)

  refine ⟨u,⟨entry,site,run⟩,⟨⟨live,frame,⟨control.trans h.keep.1,?_,?_⟩,saved⟩,
    pc.trans site.link,sp⟩,status,memory⟩
  · intro j lo hi
    exact (regs j (by omega)).trans (h.keep.2.1 j lo hi)
  · intro j ne0 ne1
    simpa only [State.readVReg128,vectors] using h.keep.2.2 j ne0 ne1

end Libp2p.RpcSub.ARM64
