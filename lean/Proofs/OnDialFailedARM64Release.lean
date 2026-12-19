import Proofs.OnDialFailedARM64Search
import Models.OnDialFailedARM64Nested
import Proofs.ConnFreeARM64Equal

namespace Libp2p.OnDialFailed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem invokeRelease (e : Boundary c s) (env : ReleaseEnvironment c s) (valid : ConnFree.Valid c.a.q.free)
    (h : Held c s t) (site : ReleaseSite c t) (prev : ready c s (project c.a t.mem))
    (data : ConnFree.Inputs t.mem.read64 c.a.state (c.frame+48) c.a.q.free) :
    ∃ u, ReleaseRun c t u ∧ At c s u (c.base+124) ∧
      releaseState c c.a.q.free (ready c s) (project c.a u.mem) := by
  obtain ⟨entry,inside⟩ := env.entry t h.frame h.live site prev valid data
  obtain ⟨u,run,abi,_,post,foot,_⟩ := ConnFree.ARM64.verified entry
  have bnd := ConnFree.ARM64.bound run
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
      have applyAll (m : Memory) (xs : List HeapFree.Edit) (a : Word) (h0 : m.canRead x n = true) :
          (HeapFree.applyEdits Memory.write64 a m xs).canRead x n = true := by
        induction xs generalizing m with
        | nil => exact h0
        | cons a xs ih => exact ih _ (PeerEvict.ARM64.writeWordReadable _ _ _ h0)
      rw [post]
      unfold ConnFree.ARM64.result ConnFree.reference HeapFree.expected
      apply applyAll
      apply PeerEvict.ARM64.writeWordReadable
      unfold ConnFree.debit
      apply PeerEvict.ARM64.writeWordReadable
      unfold ConnFree.clear ConnFree.ARM64.zero32 Memory.write32
      iterate 4 apply PeerEvict.ARM64.writeByteReadable
      unfold ConnFree.ARM64.spills
      iterate 3 apply PeerEvict.ARM64.writeWordReadable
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


end Libp2p.OnDialFailed.ARM64
