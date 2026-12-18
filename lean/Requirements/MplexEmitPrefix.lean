import Requirements.MplexEmit
import Requirements.ChunkTake

namespace Libp2p.MplexEmit

/-- A prefix is a sequence of protocol decisions over the public inputs.
It carries only the records completed so far, never an ISA state. -/
inductive Prefix (q : Request) (s : Cursor) : List Record → Spot → Prop
  | start : Prefix q s [] ⟨.entry,s⟩
  | step {rs : List Record} (e : Edge) (atSource : Prefix q s rs e.src)
      (allowed : e.ok q) : Prefix q s (rs ++ e.work q) (e.dst q)

def writeRecords {M : Type} (wr : Writer M) (base dst : Word) (q : Request)
    (mem : M) (rs : List Record) := rs.foldl (emit wr q base dst) mem

def commit {M : Type} (wr : Writer M) (base dst receipt : Word) (q : Request)
    (m : M) (r : Result) :=
  wr.store (wr.store (writeRecords wr base dst q m r.records) (base+word q.slot+24) r.flags) receipt r.used

/-- The connection and stream are distinct table entries before the heap.
Each newly exposed queue head names its then-current allocation. -/
structure Ready (q : Request) (s : Cursor) : Prop where
  conn : 2008 ≤ q.conn ∧ q.conn % 8 = 0 ∧ q.conn+1680 ≤ q.extent
  stream : 2008 ≤ q.slot ∧ q.slot % 8 = 0 ∧ q.slot+368 ≤ q.extent
  separate : q.conn+1680 ≤ q.slot ∨ q.slot+368 ≤ q.conn
  skip : q.skip.toNat < 8
  size : q.skip.toNat + q.capacity.toNat < 2^64
  transport : q.capacity.toNat ≤ 65535
  capacity : s.used ≤ q.capacity
  queue : ∀ h rest, s.queue = h::rest → h.heap.offset ≠ -1 ∧
    h.heap.extent = q.extent ∧ q.conn+1680 ≤ h.heap.start ∧ ChunkTake.Valid (take q s h)
  links : ∀ h rest, s.queue = h::rest → h.next = (rest.head?.elim (-1) fun x => x.heap.offset)
  distinct : (s.queue.map (fun h => h.heap.offset)).Nodup
  bytes : ∀ h rest, s.queue = h::rest → h.queued.toNat =
    (s.queue.map fun x => x.length.toNat - x.sent.toNat).sum

def Valid (q : Request) (s : Cursor) := ∀ rs a, Prefix q s rs a → Ready q a.cursor

end Libp2p.MplexEmit
