import Requirements.QuicEmitPrefix

namespace Libp2p.QuicEmit

/-- The caller and all five direct callees share these public buffer addresses. -/
structure Addresses where
  state : Word
  input : Word
  output : Word
  args : Word

def Addresses.events (a : Addresses) (q : Request) := a.state + word q.events
def Addresses.stream (a : Addresses) (q : Request) := a.state + word q.slot
def Addresses.pos (a : Addresses) (q : Request) (s : Cursor) := a.events q + word s.pos

variable {M : Type}

def reserved (w : Writer M) (p : Word) (r : QEvent.Reservation) (m : M) :=
  if r.enough then publish w p r m else m

def payload (w : Writer M) (a : Addresses) (q : Request) (s : Cursor) (h : Chunk) (m : M) :=
  let body := publish w (a.events q) (writing q s h) m
  let body := w.store body (a.pos q s+16) q.wire
  w.store body (a.pos q s+24) (amount q s h)

/-- Partially assembled record before the final field or queue update.
A prefix records only complete events. -/
def staged (w : Writer M) (a : Addresses) (q : Request) (m : M) (s : Cursor) : Phase → M
  | .resetRet =>
    if (reset q s).fits then emit w (a.events q) (a.stream q) m (.reset (reset q s)) else m
  | .openRet => reserved w (a.events q) (opening s) m
  | .handleRet => w.store (publish w (a.events q) (opening s) m) (a.pos q s+16) q.conn
  | .writeRet h _ => publish w (a.events q) (writing q s h) m
  | .takeRet h _ => w.consume (payload w a q s h m) (a.pos q s+32) (take q s h)
  | .closeRet => reserved w (a.events q) (closing s) m
  | .done0 => commit w a.state a.output q m (stop s)
  | .done1 => commit w a.state a.output q m (blocked s)
  | _ => m

def memory (w : Writer M) (a : Addresses) (q : Request) (m : M) (rs : List Record) (spot : Spot) :=
  staged w a q (writeRecords w a.state q m rs) spot.cursor spot.phase

/-- Initial state and metadata of each initialized queue prefix. No
instruction, private frame value or control register appears here. -/
structure Metadata (load : Word → Word) (a : Addresses) (q : Request) (s : Cursor) : Prop where
  offset : load (a.state+1504) = word q.events
  window : load (a.state+1288) = q.window
  flight : load (a.stream q+360) = s.flight
  head : load (a.stream q+88) = s.head
  length : ∀ h rest, s.queue = h::rest → load (a.state+h.heap.offset+8) = h.length
  sent : ∀ h rest, s.queue = h::rest → load (a.state+h.heap.offset+16) = h.sent

def BeforeFinish : Phase → Prop
  | .done0 | .done1 | .takeRet _ _ => False
  | _ => True

end Libp2p.QuicEmit
