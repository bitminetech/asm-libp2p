import Reference.Stream
import Reference.QConnOf
import Reference.QStreamBind
import Reference.StreamNew
import Reference.StreamAbort
import Reference.QReset

namespace Libp2p.QOpened

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

/-- The STREAM_OPENED action and the state snapshots for its possible
destinations. A zero tag identifies an inbound stream. -/
structure Request where
  wire : Word
  connection : Word
  tag : Word
  streams : Stream.Geometry
  headers : Nat → Word
  existing : Word
  owner : Nat
  flags : Word
  transport : Word
  lookup : QConnOf.Lookup
  connectionHeader : Word
  create : StreamNew.Request
  binding : QStreamBind.Binding
  abort : StreamAbort.Request
  events : Nat
  header : QRoom.Header

def Request.extent (q : Request) := q.lookup.extent
def localSlot (q : Request) := word (Stream.lookup q.streams q.headers q.tag)
def ownerOffset (q : Request) := word (q.lookup.geometry.start + q.owner * 1680)
def inbound (q : Request) := word q.lookup.result
def phase (q : Request) := q.connectionHeader >>> 32
def allocated (q : Request) := StreamNew.slot q.create
def reset (q : Request) : QReset.Input := ⟨q.header,q.wire⟩

inductive Decision where
  | ignore | reject | abort | bind | create
  deriving DecidableEq

def unwanted (q : Request) := if q.wire = 0 then Decision.ignore else .reject

def decision (q : Request) : Decision :=
  if q.tag = 0 then
    if inbound q = 0 then unwanted q
    else if phase q ≠ 6 then unwanted q
    else if q.wire = 0 then .ignore else .create
  else if localSlot q = 0 then unwanted q
  else if q.existing ≠ 0 then unwanted q
  else if q.flags &&& 1024 = 0 then unwanted q
  else if q.transport ≠ q.connection then unwanted q
  else if q.wire = 0 then .abort else .bind

/-- A failed inbound allocation resets the transport stream. An unsuccessful
local open aborts the pending stream with its original handle. -/
def reference {M : Type} (create : M → StreamNew.Request → M)
    (bind : M → QStreamBind.Binding → M) (cancel : M → StreamAbort.Request → M)
    (reject : M → QReset.Input → M) (q : Request) (m : M) :=
  match decision q with
  | .ignore => m
  | .reject => reject m (reset q)
  | .abort => cancel m q.abort
  | .bind => bind m q.binding
  | .create =>
    let n := create m q.create
    if allocated q = 0 then reject n (reset q) else bind n q.binding

end Libp2p.QOpened
