import Reference.QReset
import Reference.StreamHandle
import Reference.ChunkTake

namespace Libp2p.QuicEmit

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

/-- Public queue metadata. The heap view is taken when this chunk becomes
the head, so it includes free-list edits from earlier completed chunks. -/
structure Chunk where
  heap : HeapFree.Request
  length : Word
  sent : Word
  queued : Word
  next : Word

structure Request where
  extent : Nat
  pick : StreamHandle.Selection extent
  generation : BitVec 32
  conn : Word
  wire : Word
  window : Word
  events : Nat

structure Cursor where
  header : QRoom.Header
  flags : Word
  flight : Word
  queue : List Chunk

def Request.slot (q : Request) := Slot.recordOffset q.pick.table q.pick.index
def Request.tag (q : Request) := StreamHandle.expected q.pick q.generation
def Cursor.pos (s : Cursor) := 24 + s.header.count.toNat
def Cursor.room (s : Cursor) := QRoom.reference s.header
def Cursor.head (s : Cursor) := s.queue.head?.elim (-1) (fun h => h.heap.offset)

def bit (flags mask : Word) : Prop := flags &&& mask ≠ 0
instance (f m : Word) : Decidable (bit f m) := inferInstanceAs (Decidable (f &&& m ≠ 0))

def reset (q : Request) (s : Cursor) : QReset.Input := ⟨s.header,q.wire⟩
def opening (s : Cursor) : QEvent.Reservation := ⟨s.header,3,32⟩
def closing (s : Cursor) : QEvent.Reservation := ⟨s.header,5,24⟩
def needsClose (s : Cursor) := bit s.flags 8 ∧ ¬bit s.flags 16
instance (s : Cursor) : Decidable (needsClose s) := by unfold needsClose; infer_instance

def closeFlags (f : Word) := if f &&& 80 = 80 then f ||| 256 else f

def least (a b : Word) := if a ≤ b then a else b

def available (q : Request) (s : Cursor) (h : Chunk) :=
  least (least (q.window - s.flight) (h.length - h.sent)) 16384

def amount (q : Request) (s : Cursor) (h : Chunk) :=
  least (available q s h) (s.room - 40)

def writing (q : Request) (s : Cursor) (h : Chunk) : QEvent.Reservation :=
  ⟨s.header,4,(amount q s h + 39) &&& (-8)⟩

def take (q : Request) (s : Cursor) (h : Chunk) : ChunkTake.Request :=
  ⟨h.heap,q.slot,h.length,h.sent,h.queued,h.next,amount q s h,0⟩

def bump (s : Cursor) (n : Word) : Cursor :=
  {s with header := {s.header with count := s.header.count+n}}

def opened (s : Cursor) : Cursor := {(bump s 32) with flags := s.flags &&& (-3)}

def afterWrite (q : Request) (s : Cursor) (h : Chunk) (rest : List Chunk) : Cursor :=
  let n := amount q s h
  let tail := if h.sent+n = h.length then rest else
    {h with sent := h.sent+n, queued := h.queued-n} :: rest
  {(bump s (writing q s h).request.size) with flight := s.flight+n, queue := tail}

/-- Logical records in publication order. The payload of a write is the
prefix consumed by ChunkTake, starting at the old sent offset. -/
inductive Record where
  | reset (r : QReset.Input)
  | start (r : QEvent.Reservation) (conn tag : Word)
  | data (r : QEvent.Reservation) (wire flight : Word) (t : ChunkTake.Request)
  | close (r : QEvent.Reservation) (wire : Word)

structure Result where
  records : List Record
  flags : Word
  full : Word

def Result.add (a : Result) (r : Record) : Result := {a with records := r :: a.records}
def blocked (s : Cursor) : Result := ⟨[],s.flags,1⟩
def stop (s : Cursor) : Result := ⟨[],s.flags,0⟩

def finish (q : Request) (s : Cursor) : Result :=
  if needsClose s then
    if (closing s).enough then ⟨[.close (closing s) q.wire],closeFlags (s.flags ||| 16),0⟩
    else blocked s
  else ⟨[],closeFlags s.flags,0⟩

/-- Each successful STREAM_WRITE consumes at least 32 bytes of the event
list. The proof establishes that the zero-fuel case cannot be reached. -/
def drain (q : Request) (s : Cursor) : Nat → Result
  | 0 => blocked s
  | fuel+1 =>
    match s.queue with
    | [] => finish q s
    | h::rest =>
      if q.window ≤ s.flight then stop s
      else if s.room ≤ 40 then blocked s
      else if (writing q s h).enough then
        (drain q (afterWrite q s h rest) fuel).add (.data (writing q s h) q.wire s.flight (take q s h))
      else blocked s

def send (q : Request) (s : Cursor) :=
  if q.wire = 0 then stop s else drain q s (s.room.toNat / 32 + 1)

def reference (q : Request) (s : Cursor) : Result :=
  if bit s.flags 32 then
    if q.wire = 0 then ⟨[],s.flags ||| 256,0⟩
    else if (reset q s).fits then ⟨[.reset (reset q s)],s.flags ||| 256,0⟩
    else blocked s
  else if bit s.flags 2 then
    if (opening s).enough then (send q (opened s)).add (.start (opening s) q.conn q.tag)
    else blocked s
  else send q s

/-- The caller supplies the memory operations for the ISA, including
the child’s exact copy, queue detach and heap-free semantics. -/
structure Writer (M : Type) where
  store : M → Word → Word → M
  consume : M → Word → ChunkTake.Request → M

def publish {M : Type} (wr : Writer M) (p : Word) (r : QEvent.Reservation) (m : M) :=
  let pos := p + word r.offset
  let m := wr.store m (p+16) (word r.newCount)
  let m := wr.store m (p+word r.last) 0
  wr.store (wr.store m pos r.request.size) (pos+8) r.request.kind

def emit {M : Type} (wr : Writer M) (p stream : Word) (m : M) : Record → M
  | .reset r =>
    let a := QReset.reservation r
    wr.store (publish wr p a m) (p + word a.offset + 16) r.stream
  | .start r conn tag =>
    let pos := p + word r.offset
    wr.store (wr.store (publish wr p r m) (pos+16) conn) (pos+24) tag
  | .data r wire flight t =>
    let pos := p + word r.offset
    let body := wr.store (wr.store (publish wr p r m) (pos+16) wire) (pos+24) t.limit
    wr.store (wr.consume body (pos+32) t) (stream+360) (flight + t.limit)
  | .close r wire => wr.store (publish wr p r m) (p+word r.offset+16) wire

def result {M : Type} (wr : Writer M) (base dest : Word) (q : Request) (s : Cursor) (m : M) :=
  let r := reference q s
  let stream := base + word q.slot
  let out := r.records.foldl (emit wr (base+word q.events) stream) m
  wr.store (wr.store out (stream+24) r.flags) dest r.full

end Libp2p.QuicEmit
