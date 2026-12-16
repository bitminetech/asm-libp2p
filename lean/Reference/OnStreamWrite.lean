import Reference.OnStreamClose
import Reference.StreamQueue
import Reference.StreamAbort

namespace Libp2p.OnStreamWrite

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  row : OnStreamClose.Request
  queue : StreamQueue.Request
  abort : StreamAbort.Request
  limit : Nat

def selected (q : Request) := OnStreamClose.selected q.row
def flags (q : Request) := q.row.read (selected q + 24)
def inactive (q : Request) := flags q &&& 40
def pending (q : Request) := word q.queue.pending
def count (q : Request) := word q.queue.count
def total (q : Request) := pending q + count q
def limit (q : Request) := word q.limit

inductive Route
  | ignore
  | overflow
  | exhausted
  | queued
  deriving DecidableEq

/-- Capacity failure and allocator failure both close the stream with LIMIT.
An invalid handle or a stream already closing has no visible effect. -/
def route (q : Request) :=
  if selected q = 0 then Route.ignore
  else if inactive q ≠ 0 then Route.ignore
  else if limit q < total q then Route.overflow
  else if StreamQueue.status q.queue = 0 then Route.queued else Route.exhausted

def reference {M : Type} (enqueue abort : M → M) (q : Request) (m : M) :=
  match route q with
  | .ignore => m
  | .overflow => abort m
  | .exhausted => abort (enqueue m)
  | .queued => enqueue m

end Libp2p.OnStreamWrite
