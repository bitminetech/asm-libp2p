import Proofs.OnStreamWriteARM64CalleeMemory
namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
attribute [local instance] AppStream.ARM64.fixedPlacement AppStream.ARM64.fixedStream


theorem queueBoundary (e : CallBoundary b s q) (k : Active q) (f : Fits q) :
    StreamQueue.ARM64.CallBoundary (b+64496) (queueState b s q) q.queue :=
  e.enqueueEntry k f _ ⟨rfl,e.running,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem abortBoundary (e : CallBoundary b s q) (r : Reject q) :
    StreamAbort.ARM64.CallBoundary (b-2208) (abortState b s q) q.abort :=
  e.abortEntry r _ ⟨rfl,e.running,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem enqueueTrace (e : CallBoundary b s q) (k : Active q) (f : Fits q)
    (a : ChildArgs s t (prepared s q (marked b s q)) (b+64496) (b+108) (frame s+40) (arg s+32)) :
    StreamQueue.ARM64.events (b+64496) t q.queue = queueTrace b s q := by
  have g := StreamQueue.ARM64.tracePublic (b+64496) t (queueState b s q) q.queue q.queue.bytes
    (e.enqueueEntry k f t a) rfl a.2.2.2.2.1 (queueBoundary e k f)
    a.2.2.1 a.2.2.2.1 a.2.2.2.2.2.1
  exact g.choose_spec.choose_spec.2.2

theorem failureTrace (e : CallBoundary b s q) (r : Reject q)
    (a : ChildArgs s t ((beforeAbort b s q).write64 (frame s+72) 4)
      (b-2208) (b+136) (frame s+56) (actions s)) :
    StreamAbort.ARM64.events (b-2208) t q.abort = abortTrace b s q := by
  have g := StreamAbort.ARM64.publicTrace (b-2208) t (abortState b s q) q.abort
    (e.abortEntry r t a) (abortBoundary e r)
    a.2.2.1 a.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.1
  exact g.choose_spec.choose_spec.2.2

end Libp2p.OnStreamWrite.ARM64
