import Reference.YamuxHeader
import Reference.ChunkTake

namespace Libp2p.YamuxEmit

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  extent : Nat
  conn : Nat
  slot : Nat
  skip : Word
  capacity : Word
  id : Word

/-- The allocator snapshot is for the moment this chunk reaches the front. -/
structure Chunk where
  heap : HeapFree.Request
  length : Word
  sent : Word
  queued : Word
  next : Word

structure Cursor where
  flags : Word
  backlog : Word
  pending : Word
  receive : Word
  credit : Word
  queue : List Chunk
  used : Word

def Cursor.head (s : Cursor) := s.queue.head?.elim (-1) fun h => h.heap.offset
def Cursor.room (s : Cursor) (q : Request) := q.capacity - s.used
def Cursor.pos (s : Cursor) (q : Request) := q.skip + s.used

def bit (f k : Word) := f &&& k ≠ 0
instance (f k : Word) : Decidable (bit f k) := by unfold bit; infer_instance

def closeFlags (flags : Word) := if flags &&& 80 = 80 then flags ||| 256 else flags
def needsClose (s : Cursor) := bit s.flags 8 ∧ ¬ bit s.flags 16
instance (s : Cursor) : Decidable (needsClose s) := by unfold needsClose; infer_instance

def offer (q : Request) (s : Cursor) :=
  let n := s.room q - 12
  if s.credit < n then s.credit else n

def take (q : Request) (s : Cursor) (h : Chunk) : ChunkTake.Request :=
  ⟨h.heap,q.slot,h.length,h.sent,h.queued,h.next,offer q s,((s.pos q+12) &&& 7).toNat⟩

def opened (s : Cursor) : Cursor :=
  {s with used := s.used+12, flags := s.flags &&& (-7), backlog := if bit s.flags 4 then s.backlog-1 else s.backlog}

def granted (s : Cursor) : Cursor :=
  {s with used := s.used+12, pending := 0, receive := s.receive+s.pending}

def afterWrite (q : Request) (s : Cursor) (h : Chunk) (rest : List Chunk) : Cursor :=
  let n := ChunkTake.count (take q s h)
  let tail := if h.sent+n = h.length then rest else
    {h with sent := h.sent+n, queued := h.queued-n} :: rest
  {s with used := s.used+12+n, credit := s.credit-n, queue := tail}

structure Header where
  kind : Word
  flags : Word
  length : Word

def Header.bytes (q : Request) (h : Header) :=
  (YamuxHeader.fromWords (UInt64.ofBitVec h.kind) (UInt64.ofBitVec h.flags)
    (UInt64.ofBitVec q.id) (UInt64.ofBitVec h.length)).map UInt8.toBitVec

inductive Record where
  | reset (pos : Word)
  | start (pos : Word) (ack : Bool) (backlog : Word)
  | update (pos pending receive : Word)
  | data (pos credit : Word) (chunk : ChunkTake.Request)
  | finish (pos : Word)

def Record.pos : Record → Word
  | .reset p | .start p .. | .update p .. | .data p .. | .finish p => p

def Record.header : Record → Header
  | .reset _ => ⟨1,8,0⟩
  | .start _ ack _ => ⟨1,if ack then 2 else 1,0⟩
  | .update _ n _ => ⟨1,0,n⟩
  | .data _ _ chunk => ⟨0,0,ChunkTake.count chunk⟩
  | .finish _ => ⟨1,4,0⟩

def opening (q : Request) (s : Cursor) :=
  Record.start (s.pos q) (decide (bit s.flags 4)) s.backlog
def grant (q : Request) (s : Cursor) :=
  Record.update (s.pos q) s.pending s.receive
def writing (q : Request) (s : Cursor) (h : Chunk) :=
  Record.data (s.pos q) s.credit (take q s h)

structure Result where
  records : List Record
  flags : Word
  used : Word

def Result.add (r : Result) (h : Record) : Result := {r with records := h :: r.records}
def stop (s : Cursor) : Result := ⟨[],s.flags,s.used⟩

def finish (q : Request) (s : Cursor) : Result :=
  if needsClose s then
    if s.room q < 12 then stop s
    else ⟨[.finish (s.pos q)],closeFlags (s.flags ||| 16),s.used+12⟩
  else ⟨[],closeFlags s.flags,s.used⟩

/-- Each data frame consumes its twelve-byte header before the payload. -/
def drain (q : Request) (s : Cursor) : Nat → Result
  | 0 => stop s
  | fuel+1 =>
    match s.queue with
    | [] => finish q s
    | h::rest =>
      if s.credit = 0 then stop s
      else if s.room q < 13 then stop s
      else (drain q (afterWrite q s h rest) fuel).add (writing q s h)

def send (q : Request) (s : Cursor) := drain q s ((s.room q).toNat/12 + 1)

def update (q : Request) (s : Cursor) :=
  if s.pending < 65536 then send q s
  else if s.room q < 12 then stop s
  else (send q (granted s)).add (grant q s)

def reference (q : Request) (s : Cursor) : Result :=
  if bit s.flags 32 then
    if s.room q < 12 then stop s
    else ⟨[.reset (s.pos q)],s.flags ||| 256,s.used+12⟩
  else if bit s.flags 6 then
    if s.room q < 12 then stop s
    else (update q (opened s)).add (opening q s)
  else update q s

structure Writer (M : Type) where
  store : M → Word → Word → M
  put : M → Word → List (BitVec 8) → M
  consume : M → Word → ChunkTake.Request → M

def emit {M : Type} (wr : Writer M) (q : Request) (base dst : Word)
    (m : M) (r : Record) :=
  let stream := base+word q.slot
  let p := dst+r.pos
  let header := fun mem => wr.put mem p (Header.bytes q r.header)
  match r with
  | .reset _ | .finish _ => header m
  | .start _ ack backlog =>
    if ack then wr.store (header m) (base+word q.conn+1536) (backlog-1) else header m
  | .update _ pending receive =>
    wr.store (wr.store (header m) (stream+72) (receive+pending)) (stream+80) 0
  | .data _ credit t =>
    let body := wr.consume m ((p+12) &&& (-8)) t
    wr.store (header body) (stream+64) (credit-ChunkTake.count t)

def result {M : Type} (wr : Writer M) (base dst receipt : Word) (q : Request) (s : Cursor) (m : M) :=
  let r := reference q s
  let out := r.records.foldl (emit wr q base dst) m
  wr.store (wr.store out (base+word q.slot+24) r.flags) receipt r.used

end Libp2p.YamuxEmit
