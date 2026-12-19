import Proofs.PruneToARM64Equal
import Proofs.OnUnsubscribeARM64Shield
import Proofs.OnUnsubscribeARM64Pruning

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

open PruneTo.ARM64 in
theorem pruneReadable {b : Word} {q : PruneTo.Request} (entry : PruneTo.ARM64.CallBoundary b t q) :
    ∀ a n, t.mem.canRead a n = true → (PruneTo.ARM64.result b t q).canRead a n = true := by
  obtain ⟨v,_,h,lk,p,a⟩ := beginHeader entry
  obtain ⟨w,_,ce,post⟩ := roundCall entry h lk p a
  obtain ⟨x,_,h,lk,p,a⟩ := prepareSend entry post
  obtain ⟨y,_,_,_,_,d⟩ := invoke entry h lk p a
  exact (full d).2.1

theorem pruneCall (e : Boundary c s) (env : Environment c s)
    (h : Pruning c s t i j) (yes : active c.a.q i)
    (fit : j < c.a.q.peers) (member : joined (c.a.q.row j)) :
    ∃ u es, PruneRun c j t u es ∧ PruneDone c s u i j := by
  have row := e.geometry.rows i yes j fit member
  obtain ⟨peers,topics,count,matrix,previous⟩ := env.pruneFields i yes j fit member _ h.prior
  have data : PruneTo.Inputs t.mem.read64 c.a.state (c.frame+80) (c.a.q.row j).prune := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,previous⟩
    · rw [row.peer];exact h.rack.peer
    · rw [row.topic,BitVec.add_assoc];exact h.rack.which
    · rw [row.now,BitVec.add_assoc];exact h.rack.time
    · rw [row.start];exact peers
    · rw [row.offset];exact topics
    · rw [row.count];exact count
    · rw [row.matrix];exact matrix
    · rw [row.duration,BitVec.add_assoc];exact h.rack.duration
  obtain ⟨entry,inside⟩ := env.prune i yes j fit member t h.frame h.live
    h.site h.prior row.prune data
  obtain ⟨u,run,abi,_,post,foot⟩ := PruneTo.ARM64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.cells x = t.mem.cells x :=
    foot.2 x (fun hy => no (inside x hy))
  have unchanged : Beyond c t.mem u.mem := by
    intro x no
    simp only [Memory.read8,outside x no]
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have prior : afterPrune c s i j (project c.a u.mem) := by
    refine ⟨t,h.prior,h.site,data,?_⟩
    rw [post]
  have frame : Same c s u.mem := by
    refine ⟨fun x no => (outside x (sub x no)).trans (h.frame.cells x no),?_,?_⟩
    · intro x n ok
      rw [post]
      exact (pruneReadable entry) x n (h.frame.read _ _ ok)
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
