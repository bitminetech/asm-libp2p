import Proofs.QuicEmitARM64Applied
import Models.QuicEmitARM64Contract
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

variable {b : Word} {s u t : State} {q : Request} {initial : Cursor}

theorem bridge (entry : Boundary b s q initial)
    {e : Edge} {rs : List Record} {job : Job}
    (path : Prefix q initial rs e.src) (ok : e.ok q) (called : e.job q = some job)
    (h : PreCall s q rs e (instanceAt b s q e job) u) :
    ∃ t, Child (instanceAt b s q e job) u t ∧
      Back (instanceAt b s q e job) u t ∧
      PeerEvict.ARM64.Stable (working s q) u.mem t.mem ∧
      reply (instanceAt b s q e job) (t.mem.read64) ((third (instanceAt b s q e job)).getD 0) ∧
      Agree (scratch s) (model s q (rs ++ e.work q) (e.dst q)) t.mem := by
  obtain ⟨trusted,space,loan⟩ := entry.loader rs e job path ok called u h
  obtain ⟨_,_,args,_,same⟩ := h
  obtain ⟨t,child,back,mem⟩ := invoke args trusted
  have edits := childWrites child space
  have publicState := applied child loan same mem
  have answer := received child loan mem

  have env := readStable trusted mem
  have confined : PeerEvict.ARM64.Stable (working s q) u.mem t.mem :=
    ⟨env.1,env.2.1,env.2.2.1,edits⟩
  refine ⟨t,child,back,confined,answer,?_⟩
  have ready : Ready q e.cursor := by
    have sameCursor : e.src.cursor = e.cursor := by obtain ⟨op,_⟩ := e; cases op <;> rfl
    rw [← sameCursor]
    exact entry.valid _ _ path
  have eq := updateAt (a:=(buffers s)) (b:=b)
    (back:=resume b e.op) (stack:=frame s) (wr:=writer (buffers s))
    e rs s.mem job called ok ready
  unfold model
  rw [← eq]
  exact publicState

end Libp2p.QuicEmit.ARM64
