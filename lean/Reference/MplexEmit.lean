import Reference.MplexHeader
import Reference.ChunkTake

namespace Libp2p.MplexEmit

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
  queue : List Chunk
  used : Word

def Cursor.head (s : Cursor) := s.queue.head?.elim (-1) fun h => h.heap.offset
def Cursor.room (s : Cursor) (q : Request) := q.capacity - s.used
def Cursor.pos (s : Cursor) (q : Request) := q.skip + s.used

def bit (f k : Word) := f &&& k ≠ 0
instance (f k : Word) : Decidable (bit f k) := by unfold bit; infer_instance

def closeFlags (flags : Word) := if bit flags 64 ∧ bit flags 16 then flags ||| 256 else flags
def needsClose (s : Cursor) := bit s.flags 8 ∧ ¬ bit s.flags 16
instance (s : Cursor) : Decidable (needsClose s) := by unfold needsClose; infer_instance

/-- The stream name is the ASCII decimal expansion of its unsigned ID. -/
def digits (v : Word) : Nat → List (BitVec 8)
  | 0 => []
  | k+1 =>
    let d := ((v % 10) + 48).setWidth 8
    let next := v / 10
    d :: if next = 0 then [] else digits next k

def name (q : Request) := (digits q.id 20).reverse

structure Header where
  kind : Word
  length : Word

def key (q : Request) (h : Header) := (q.id <<< 3) ||| h.kind

def Header.bytes (q : Request) (h : Header) :=
  (MplexHeader.wire (UInt64.ofBitVec (key q h)) (UInt64.ofBitVec h.length)).map UInt8.toBitVec

def Header.size (q : Request) (h : Header) := word (Header.bytes q h).length

def side (s : Cursor) (receiver : Word) := (s.flags &&& 1) + receiver
def resetHeader (s : Cursor) : Header := ⟨side s 5,0⟩
def openHeader (q : Request) : Header := ⟨0,word (name q).length⟩
def closeHeader (s : Cursor) : Header := ⟨side s 3,0⟩

def amount (q : Request) (s : Cursor) (h : Chunk) :=
  let left := h.length-h.sent
  let avail := s.room q-16
  if left < avail then left else avail

def dataHeader (q : Request) (s : Cursor) (h : Chunk) : Header := ⟨side s 1,amount q s h⟩

def payload (q : Request) (s : Cursor) (h : Chunk) :=
  s.pos q + Header.size q (dataHeader q s h)

def take (q : Request) (s : Cursor) (h : Chunk) : ChunkTake.Request :=
  ⟨h.heap,q.slot,h.length,h.sent,h.queued,h.next,amount q s h,((payload q s h) &&& 7).toNat⟩

def opened (q : Request) (s : Cursor) : Cursor :=
  {s with used := s.used+Header.size q (openHeader q)+word (name q).length, flags := s.flags &&& (-3)}

def afterWrite (q : Request) (s : Cursor) (h : Chunk) (rest : List Chunk) : Cursor :=
  let n := ChunkTake.count (take q s h)
  let tail := if h.sent+n = h.length then rest else
    {h with sent := h.sent+n, queued := h.queued-n} :: rest
  {s with used := s.used+Header.size q (dataHeader q s h)+n, queue := tail}

inductive Body where
  | empty
  | streamName
  | data (chunk : ChunkTake.Request)

structure Record where
  pos : Word
  header : Header
  body : Body

def reset (q : Request) (s : Cursor) : Record := ⟨s.pos q,resetHeader s,.empty⟩
def opening (q : Request) (s : Cursor) : Record := ⟨s.pos q,openHeader q,.streamName⟩
def closing (q : Request) (s : Cursor) : Record := ⟨s.pos q,closeHeader s,.empty⟩
def writing (q : Request) (s : Cursor) (h : Chunk) : Record :=
  ⟨s.pos q,dataHeader q s h,.data (take q s h)⟩

structure Result where
  records : List Record
  flags : Word
  used : Word

def Result.add (r : Result) (h : Record) : Result := {r with records := h :: r.records}
def stop (s : Cursor) : Result := ⟨[],s.flags,s.used⟩

def finish (q : Request) (s : Cursor) : Result :=
  if needsClose s then
    if s.room q < 16 then stop s
    else ⟨[closing q s],closeFlags (s.flags ||| 16),s.used + Header.size q (closeHeader s)⟩
  else ⟨[],closeFlags s.flags,s.used⟩

/-- Every message uses at least two bytes even if the head is empty. -/
def drain (q : Request) (s : Cursor) : Nat → Result
  | 0 => stop s
  | fuel+1 =>
    match s.queue with
    | [] => finish q s
    | h::rest =>
      if s.room q < 17 then stop s
      else (drain q (afterWrite q s h rest) fuel).add (writing q s h)

def send (q : Request) (s : Cursor) := drain q s ((s.room q).toNat/2 + 1)

def reference (q : Request) (s : Cursor) : Result :=
  if bit s.flags 32 then
    if s.room q < 16 then stop s
    else ⟨[reset q s],s.flags ||| 256,s.used + Header.size q (resetHeader s)⟩
  else if bit s.flags 2 then
    if s.room q < 48 then stop s
    else (send q (opened q s)).add (opening q s)
  else send q s

structure Writer (M : Type) where
  store : M → Word → Word → M
  put : M → Word → List (BitVec 8) → M
  consume : M → Word → ChunkTake.Request → M

def emit {M : Type} (wr : Writer M) (q : Request) (_base dst : Word)
    (m : M) (r : Record) :=
  let p := dst+r.pos
  let out := wr.put m p (Header.bytes q r.header)
  let body := p + Header.size q r.header
  match r.body with
  | .empty => out
  | .streamName => wr.put out body (name q)
  | .data t => wr.consume out (body &&& (-8)) t

def result {M : Type} (wr : Writer M) (base dst receipt : Word) (q : Request) (s : Cursor) (m : M) :=
  let r := reference q s
  let out := r.records.foldl (emit wr q base dst) m
  wr.store (wr.store out (base+word q.slot+24) r.flags) receipt r.used

end Libp2p.MplexEmit
