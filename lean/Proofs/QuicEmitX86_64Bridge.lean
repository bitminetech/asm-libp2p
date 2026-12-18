import Proofs.QuicEmitX86_64Applied
import Models.QuicEmitX86_64Contract
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

variable {r : Rights} {b : Word} {s u t : Cpu} {q : Request} {initial : Cursor}

theorem bridge (entry : Boundary r b s q initial)
    {e : Edge} {rs : List Record} {job : Job}
    (path : Prefix q initial rs e.src) (ok : e.ok q) (called : e.job q = some job)
    (h : PreCall s q rs e (instanceAt b s q e job) u) :
    ∃ t, Child r (instanceAt b s q e job) u t ∧
      Back (instanceAt b s q e job) u t ∧
      Agree (working s q) u.mem t.mem ∧
      reply (instanceAt b s q e job) (read t.mem) ((third (instanceAt b s q e job)).getD 0) ∧
      Agree (scratch s) (model s q (rs ++ e.work q) (e.dst q)) t.mem := by
  obtain ⟨trusted,space,loan⟩ := entry.loader rs e job path ok called u h
  obtain ⟨_,args,_,same⟩ := h
  obtain ⟨t,child,back,mem⟩ := invoke args trusted
  have edits := childWrites child space
  have publicState := applied child loan same mem
  have answer := received child loan mem
  refine ⟨t,child,back,edits,answer,?_⟩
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

end Libp2p.QuicEmit.X86_64
