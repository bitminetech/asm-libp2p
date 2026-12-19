import Proofs.GSAnnounceARM64Equal
import Proofs.OnUnsubscribeARM64Shield
import Proofs.OnUnsubscribeARM64Sending

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

open GSAnnounce.ARM64 in
theorem announceReadable {b : Word} {q : GSAnnounce.Request} (entry : GSAnnounce.ARM64.CallBoundary b t q) :
    ∀ a n, t.mem.canRead a n = true → (GSAnnounce.ARM64.result b t q).canRead a n = true := by
  obtain ⟨v,_,h,key,pos,num⟩ := beginHeader entry
  obtain ⟨u,_,_,_,mem,st⟩ :=
    execute entry h (initialSaved _ _) key pos num entry.rows entry.valid.peers (fun _ h => h) entry.valid.count
  change u.mem = GSAnnounce.ARM64.result b t q at mem
  rw [← mem]
  exact st.stable.2.1

theorem announceCall (e : Boundary c s) (env : Environment c s)
    (h : Sending c s t i) (yes : active c.a.q i) :
    ∃ u es, AnnounceRun c i t u es ∧ AnnounceDone c s u i := by
  have ann := e.geometry.announce i yes
  have data : GSAnnounce.Header t.mem.read64 (c.frame+56) c.a.q.announce := by
    unfold GSAnnounce.Header
    rw [ann.start,ann.count,ann.topic,ann.subscribe]
    simp only [BitVec.add_assoc]
    exact ⟨h.rack.first,h.rack.total,h.rack.offset,h.rack.zero80,h.rack.zero88,h.rack.zero96⟩
  obtain ⟨entry,inside⟩ := env.announce i yes t h.frame h.live
    h.site h.prior ann.valid data
  obtain ⟨u,run,abi,_,post,foot⟩ := GSAnnounce.ARM64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.cells x = t.mem.cells x :=
    foot.2 x (fun hy => no (inside x hy))
  have unchanged : Beyond c t.mem u.mem := by
    intro x no
    simp only [Memory.read8,outside x no]
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have prior : published c s i (project c.a u.mem) := by
    refine ⟨t,h.prior,h.site,data,?_⟩
    rw [post]
  have frame : Same c s u.mem := by
    refine ⟨fun x no => (outside x (sub x no)).trans (h.frame.cells x no),?_,?_⟩
    · intro x n ok
      rw [post]
      exact (announceReadable entry) x n (h.frame.read _ _ ok)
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
  exact ⟨u,_,⟨entry,h.site,run,rfl⟩,
    ⟨⟨⟨status.trans h.live,frame,keep,h.saved.keep e unchanged⟩,pc.trans h.site.link,sp.trans h.site.stack⟩,h.rack.keep e unchanged,prior⟩⟩

end Libp2p.OnUnsubscribe.ARM64
