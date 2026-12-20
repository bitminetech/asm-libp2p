import EthLib.Networking.Libp2p.Mplex
import Reference.MuxFind
import Reference.MuxRst
import Reference.StreamNew
import Reference.MuxEndFrame
import Reference.MuxError

namespace Libp2p.MplexFrame

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Byte := BitVec 8

structure Request where
  header : Word
  length : Word
  error : MuxError.Request
  stream : StreamNew.Request
  chain : List MuxFind.Entry
  resets : Word
  finish : MuxEndFrame.Request

def Request.extent (q : Request) := q.error.extent
def Request.capacity (q : Request) := q.error.capacity
def offset (q : Request) := MuxError.offset q.error
def flag (q : Request) := q.header &&& 7
def wire (q : Request) := q.header >>> 3
def side (q : Request) := flag q &&& 1
def query (q : Request) : MuxFind.Request :=
  ⟨q.extent,q.stream.streams.offset,q.stream.streams.heads.length,wire q,side q,q.chain⟩
def lookup (q : Request) := MuxFind.reference (query q)
def index (q : Request) := word (StreamIndex.slotIndex q.stream.streams.offset (lookup q).toNat)
/-- EthLib supplies the payload limit and the last defined flag. The node
    restricts IDs to 28 bits so that a reset fits a queue entry. -/
def malformed (q : Request) : Bool :=
  decide (EthLib.Networking.Libp2p.Mplex.maxData < q.length.toNat) ||
    q.header >>> 31 != 0 ||
    flag q == word (EthLib.Networking.Libp2p.Mplex.Flag.resetInitiator.toNat + 1)

theorem malformed_fields (q : Request) :
    malformed q = (decide (1048576 < q.length.toNat) || q.header >>> 31 != 0 || flag q == 7#64) := rfl
def signal (q : Request) : Word := if (flag q).toNat < 5 then 4 else 8

structure Effects (M : Type) where
  store : M → Word → Word → M
  create : StreamNew.Request → M → M
  reset : Word → Word → M → M
  finish : MuxEndFrame.Request → M → M
  fail : MuxError.Request → M → M

def prepare {M : Type} (e : Effects M) (p : Word) (q : Request) (m : M) :=
  e.store (e.store (e.store m (p+1472) q.length) (p+1464) (-1)) (p+1480) 0

/-- NewStream carries a name, never stream payload. Closing flags take
effect after the last payload byte, including at the header for empty frames. -/
def reference {M : Type} (e : Effects M) (state : Word) (q : Request) (m : M) : Word × M :=
  (0, if malformed q then e.fail q.error m else
    let p := state + word (offset q)
    let n := prepare e p q m
    if flag q = 0 then
      if lookup q ≠ 0 then e.fail q.error n else
      let u := e.create q.stream n
      if StreamNew.slot q.stream = 0 then e.reset q.resets (q.header+5) u else u
    else if lookup q = 0 then n else
      let u := e.store n (p+1464) (index q)
      if (flag q).toNat < 3 then
        if q.length = 0 then e.store u (p+1464) (-1) else u
      else
        let v := e.store u (p+1480) (signal q)
        if q.length = 0 then e.finish q.finish v else v)

end Libp2p.MplexFrame
