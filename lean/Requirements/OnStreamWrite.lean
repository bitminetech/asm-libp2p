import Reference.OnStreamWrite
import Requirements.StreamQueue
import Requirements.StreamAbort

namespace Libp2p.OnStreamWrite

def Active (q : Request) := selected q ≠ 0 ∧ inactive q = 0
def Fits (q : Request) := q.queue.pending + q.queue.count ≤ q.limit
def Reject (q : Request) := Active q ∧ (¬Fits q ∨ ¬StreamQueue.Sufficient q.queue)

structure Valid (q : Request) : Prop where
  row : OnStreamClose.Valid q.row
  cap : q.limit < 2^64
  eventSize : 32 + q.queue.count < 2^64
  sum : Active q → q.queue.pending + q.queue.count < 2^64
  stream : Active q → q.queue.stream = selected q
  queue : Active q → Fits q → StreamQueue.Valid q.queue
  extent : Active q → Fits q → q.queue.heap.extent = q.row.extent
  abort : Reject q → StreamAbort.Valid q.abort
  resetExtent : Reject q → q.abort.reset.heap.extent = q.row.extent
  slot : Reject q → q.abort.reset.slot = selected q
  kind : Reject q → q.abort.kind = 3
  original : Reject q → q.abort.reset.flags = flags q
  handle : Reject q → q.abort.handle = q.row.handle
  reason : Reject q → q.abort.failure.reason = 4

def Outcome (q : Request) :=
  OnStreamClose.Outcome q.row ∧
  (route q = .ignore ↔ ¬Active q) ∧
  (route q = .overflow ↔ Active q ∧ ¬Fits q) ∧
  (route q = .exhausted ↔ Active q ∧ Fits q ∧ ¬StreamQueue.Sufficient q.queue) ∧
  (route q = .queued ↔ Active q ∧ Fits q ∧ StreamQueue.Sufficient q.queue) ∧
  (Reject q → StreamAbort.Outcome q.abort ∧ q.abort.handle = q.row.handle ∧
    q.abort.failure.reason = 4 ∧ StreamAbort.notice q.abort = .reset)

def Inputs (load : Word → Word) (state event : Word) (q : Request) :=
  OnStreamClose.DataAt load state event q.row ∧
  load (event+24) = count q ∧ load (state+720) = limit q ∧
  (Active q → load (state+word (selected q)+104) = pending q)

end Libp2p.OnStreamWrite
