import Reference.StreamNew
import Reference.MuxFind
import Reference.MuxRst

namespace Libp2p.YamuxStream

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  stream : StreamNew.Request
  chain : List MuxFind.Entry
  side : Word
  flags : Word
  backlog : Word
  resets : Word

def conn (q : Request) := StreamNew.conn q.stream
def query (q : Request) (side : Word) : MuxFind.Request :=
  ⟨q.stream.extent,q.stream.streams.offset,q.stream.streams.heads.length,q.stream.wire,side,q.chain⟩

def lookup (q : Request) (side : Word) := MuxFind.reference (query q side)

/-- A dialer receives even IDs and a listener receives odd IDs. -/
def peerID (q : Request) := (q.stream.wire &&& 1#64) != (q.flags &&& 1#64)

inductive Decision where
  | existing (off : Word)
  | protocolError
  | reset
  | opened (off : Word)
  deriving DecidableEq, Repr

/-- The first side is zero for SYN and one for ordinary data or a window update. -/
def decideFrame (q : Request) : Decision :=
  if q.side = 0 then
    if !peerID q || lookup q 0 != 0 then .protocolError
    else if 256 ≤ q.backlog.toNat || StreamNew.slot q.stream == 0 then .reset
    else .opened (StreamNew.slot q.stream)
  else
    let localSlot := lookup q 1
    .existing (if localSlot = 0 then lookup q 0 else localSlot)

def answer (q : Request) : Word :=
  match decideFrame q with
  | .existing off | .opened off => off
  | .protocolError => -1
  | .reset => 0

def enqueue {M : Type} (store : M → Word → Word → M) (store32 : M → Word → BitVec 32 → M)
    (p : Word) (q : Request) (m : M) : M :=
  let queue := p + conn q + 1632
  if MuxRst.hasRoom q.resets then
    let n := store32 m (queue + word (MuxRst.slotOffset q.resets)) (q.stream.wire.setWidth 32)
    store n queue (MuxRst.nextCount q.resets)
  else m

def reference {M : Type} (store : M → Word → Word → M) (store32 : M → Word → BitVec 32 → M)
    (p out : Word) (q : Request) (m : M) :=
  match decideFrame q with
  | .existing off => store m out off
  | .protocolError => store m out (-1)
  | .reset => enqueue store store32 p q (store m out 0)
  | .opened off =>
      let n := StreamNew.reference store p out q.stream m
      let n := store n (p+off+24) 4
      store n (p+conn q+1536) (q.backlog+1)

end Libp2p.YamuxStream
