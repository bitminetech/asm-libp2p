import Requirements.QuicEmit
import Requirements.ChunkTake

namespace Libp2p.QuicEmit

/-- A prefix is a sequence of protocol decisions over the public inputs.
It carries only the records completed so far, never an ISA state. -/
inductive Prefix (q : Request) (s : Cursor) : List Record → Spot → Prop
  | start : Prefix q s [] ⟨.entry,s⟩
  | step {rs : List Record} (e : Edge) (atSource : Prefix q s rs e.src)
      (allowed : e.ok q) : Prefix q s (rs ++ e.work q) (e.dst q)

def writeRecords {M : Type} (wr : Writer M) (base : Word) (q : Request)
    (mem : M) (rs : List Record) := rs.foldl (emit wr (base+word q.events) (base+word q.slot)) mem

def commit {M : Type} (wr : Writer M) (base dest : Word) (q : Request)
    (m : M) (r : Result) :=
  wr.store (wr.store (writeRecords wr base q m r.records) (base+word q.slot+24) r.flags) dest r.full

/-- The stream queue is initialized. Each newly exposed head describes
the then-current free lists. The actual heap allocation ends before
the event array, whose extent is supplied separately. -/
structure Ready (q : Request) (s : Cursor) : Prop where
  valid : QRoom.EventListCapacity s.header
  table : q.pick.table.start + q.pick.table.count * 368 ≤ q.events
  capacity : q.events + s.header.size.toNat ≤ q.extent
  aligned : q.events % 8 = 0
  queue : ∀ h rest, s.queue = h::rest → h.heap.offset ≠ -1 ∧
    h.heap.extent ≤ q.events ∧ ChunkTake.Valid (take q s h)
  links : ∀ h rest, s.queue = h::rest → h.next = (rest.head?.elim (-1) fun x => x.heap.offset)
  distinct : (s.queue.map (fun h => h.heap.offset)).Nodup
  bytes : ∀ h rest, s.queue = h::rest → h.queued.toNat =
    (s.queue.map fun x => x.length.toNat - x.sent.toNat).sum

def Valid (q : Request) (s : Cursor) := ∀ rs a, Prefix q s rs a → Ready q a.cursor

end Libp2p.QuicEmit
