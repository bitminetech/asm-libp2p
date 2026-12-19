import Proofs.ConnCloseARM64Handle
import Models.ConnCloseARM64Send
import Proofs.ConnSendCloseARM64Equal

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem invokeSend (e : Boundary c s) (env : SendEnvironment c s)
    (valid : ConnSendClose.Valid c.a.q.send)
    (h : Held c s t) (site : SendSite c t)
    (prev : marked c s (project c.a t.mem))
    (handle : t.mem.read64 (c.frame+48) = c.a.q.send.handle) :
    ∃ u, SendRun c t u ∧ At c s u (c.base+140) ∧
      sendState c c.a.q.send (marked c s) (project c.a u.mem) := by
  obtain ⟨flags,extent,off,count⟩ := env.fields _ prev
  have data : ConnSendClose.Inputs t.mem.read64 c.a.connection c.a.actions (c.frame+48) c.a.q.send :=
    ⟨flags,extent,off,count,handle⟩
  obtain ⟨entry,inside⟩ := env.entry t h.frame h.live site prev valid data
  obtain ⟨u,run,abi,_,post,foot⟩ := ConnSendClose.ARM64.verified entry
  obtain ⟨v,rv,bnd,_⟩ := ConnSendClose.ARM64.equal.termination _ _ _ entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.cells x = t.mem.cells x :=
    foot.2 x (fun hy => no (inside x hy))
  have unchanged : Beyond c t.mem u.mem := by
    intro x no
    simp only [Memory.read8,outside x no]
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have frame : Same c s u.mem := by
    refine ⟨fun x no => (outside x (sub x no)).trans (h.frame.cells x no),?_,?_⟩
    · intro x n ok
      rw [post]
      unfold ConnSendClose.ARM64.result ConnSendClose.reference
      apply PeerEvict.ARM64.writeWordReadable
      split
      · exact h.frame.read _ _ ok
      split
      · unfold ConnSendClose.appendClose
        iterate 4 apply PeerEvict.ARM64.writeWordReadable
        exact h.frame.read _ _ ok
      exact h.frame.read _ _ ok
    · intro x n ok
      rw [Memory.canWrite,allPerm_congr foot.1]
      exact h.frame.write _ _ ok
  have reg := abi.2.2
  have same := abi.2.1
  have status : u.status = t.status := by exact (congrArg State.status same : (ambient u).status = (ambient t).status)
  have sp : u.sp = t.sp := by exact (congrArg State.sp same : (ambient u).sp = (ambient t).sp)
  have control : retained u = retained t := by
    unfold retained ScoreMeshLeave.ARM64.retained
    rw [same]
  have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs same : (ambient u).vregs = (ambient t).vregs)
  have pc := abi.1
  have keep : kept s u := by
    refine ⟨control.trans h.keep.1,fun j lo hi => (reg j (by omega)).trans (h.keep.2.1 j lo hi),?_⟩
    intro j ne0 ne1
    simpa only [State.readVReg128,vectors] using h.keep.2.2 j ne0 ne1
  refine ⟨u,⟨entry,site,run,bnd⟩,⟨⟨status.trans h.live,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,sp.trans site.stack⟩,t,prev,site,data,?_⟩
  rw [post]



end Libp2p.ConnClose.ARM64
