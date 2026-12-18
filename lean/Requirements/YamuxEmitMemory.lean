import Requirements.YamuxEmitPrefix

namespace Libp2p.YamuxEmit

/-- The caller and both direct callees share these public buffer addresses. -/
structure Addresses where
  state : Word
  input : Word
  output : Word
  receipt : Word
  args : Word

def Addresses.connection (a : Addresses) (q : Request) := a.state + word q.conn
def Addresses.stream (a : Addresses) (q : Request) := a.state + word q.slot
def Addresses.pos (a : Addresses) (q : Request) (s : Cursor) := a.output + s.pos q

variable {M : Type}

def Addresses.body (a : Addresses) (pos : Word) := (a.output+pos+12) &&& (-8)

/-- The payload is written before its frame header is published. -/
def staged (w : Writer M) (a : Addresses) (q : Request) (m : M) (s : Cursor) : Phase → M
  | .takeRet h _ | .writeRet h _ => w.consume m (a.body (s.pos q)) (take q s h)
  | .done => commit w a.state a.output a.receipt q m (stop s)
  | _ => m

def memory (w : Writer M) (a : Addresses) (q : Request) (m : M) (rs : List Record) (spot : Spot) :=
  staged w a q (writeRecords w a.state a.output q m rs) spot.cursor spot.phase

/-- Initial state and metadata of each initialized queue prefix. No
instruction, private frame value or control register appears here. -/
structure Metadata (load : Word → Word) (a : Addresses) (q : Request) (s : Cursor) : Prop where
  backlog : load (a.connection q+1536) = s.backlog
  credit : load (a.stream q+64) = s.credit
  receive : load (a.stream q+72) = s.receive
  pending : load (a.stream q+80) = s.pending
  head : load (a.stream q+88) = s.head
  length : ∀ h rest, s.queue = h::rest → load (a.state+h.heap.offset+8) = h.length
  sent : ∀ h rest, s.queue = h::rest → load (a.state+h.heap.offset+16) = h.sent

def BeforeFinish : Phase → Prop
  | .done | .takeRet _ _ | .writeRet _ _ => False
  | _ => True

end Libp2p.YamuxEmit
