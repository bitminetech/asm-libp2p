import Proofs.OnStreamWriteX86_64Select
namespace Libp2p.OnStreamWrite.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream
open StreamQueue.X86_64 (weaken self)

theorem queueBoundary (e : Boundary r b s q) (k : Active q) (f : Fits q) :
    StreamQueue.X86_64.Boundary (queueRights r) (b+69664) (queueState b s q) q.queue :=
  e.enqueueEntry k f _ ⟨rfl,e.live,rfl,rfl,rfl,rfl,rfl⟩

theorem abortBoundary (e : Boundary r b s q) (reject : Reject q) :
    StreamAbort.X86_64.Boundary r (b-2096) (abortState b s q) q.abort :=
  e.abortEntry reject _ ⟨rfl,e.live,rfl,rfl,rfl,rfl,rfl⟩

theorem enqueueTrace (e : Boundary r b s q) (k : Active q) (f : Fits q)
    (a : ChildArgs s t (prepared s q (marked b s q)) (b+69664) (b+121) (frame s+24) (arg s+32)) :
    StreamQueue.X86_64.events (b+69664) t q.queue = queueTrace b s q := by
  have g := StreamQueue.X86_64.tracePublic (queueRights r) (b+69664) t (queueState b s q) q.queue q.queue.bytes
    (e.enqueueEntry k f t a) rfl a.2.2.2.2.1 (queueBoundary e k f)
    a.2.2.1 a.2.2.2.1 a.2.2.2.2.2.1
  exact g.choose_spec.choose_spec.2.2

theorem failureTrace (e : Boundary r b s q) (reject : Reject q)
    (a : ChildArgs s t (write (beforeAbort b s q) (frame s+56) 4)
      (b-2096) (b+154) (frame s+40) (actions s)) :
    StreamAbort.X86_64.events (b-2096) t q.abort = abortTrace b s q := by
  have g := StreamAbort.X86_64.publicTrace r (b-2096) t (abortState b s q) q.abort
    (e.abortEntry reject t a) (abortBoundary e reject)
    a.2.2.1 a.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.1
  exact g.choose_spec.choose_spec.2.2


end Libp2p.OnStreamWrite.X86_64
