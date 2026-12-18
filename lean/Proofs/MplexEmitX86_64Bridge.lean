import Proofs.MplexEmitX86_64Receipt
import Proofs.MplexEmitX86_64Applied
import Models.MplexEmitX86_64Contract
namespace Libp2p.MplexEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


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
      reply (instanceAt b s q e job) (read t.mem) t.mem.read ∧
      Agree (scratch s) (model s q (rs ++ e.work q) (e.dst q)) t.mem := by
  obtain ⟨trusted,space,loan⟩ := entry.loader rs e job path ok called u h
  obtain ⟨_,args,input,same⟩ := h
  obtain ⟨t,child,back,mem⟩ := invoke args input trusted
  have edits := childWrites child mem space
  have publicState := applied child loan same mem
  have answer := received child loan input mem
  refine ⟨t,child,back,edits,answer,?_⟩
  have eq := updateAt (a:=(buffers s)) (b:=b)
    (back:=resume b e.op) (stack:=frame s) (wr:=writer (buffers s))
    e rs s.mem job called
  unfold model
  rw [← eq]
  exact publicState

end Libp2p.MplexEmit.X86_64
