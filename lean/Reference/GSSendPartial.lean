import Reference.GSRpc
import Reference.GSPush

namespace Libp2p.GSSendPartial
open EthLib.Networking.Encoding.Protobuf

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := GSRpc.word

inductive Field where
  | topic | group | message | metadata

def Field.number : Field → UInt64
  | .topic => 1
  | .group => 2
  | .message => 3
  | .metadata => 4

structure Part where
  field : Field
  offset : Word
  bytes : List Byte

def Part.tag (f : Part) : Word := f.field.number.toBitVec * 8 + 2
def Part.size (f : Part) := word f.bytes.length
def Part.encode (f : Part) : List Byte :=
  (PBHead.wire f.field.number (UInt64.ofNat f.bytes.length)).map UInt8.toBitVec ++ f.bytes

structure Request where
  parts : List Part
  extent : Nat
  heap : GSAlloc.Request
  push : GSPush.Request

def pack (xs : List Part) := xs.flatMap Part.encode
def payload (q : Request) := pack q.parts
def rpc (q : Request) : GSRpc.Request := ⟨q.heap, word (payload q).length, 10⟩
def place (q : Request) := GSRpc.place (rpc q)
def address (p : Word) (q : Request) := p + place q

def prepare {M : Type} (store : M → Word → Word → M) (a : Word) (q : Request) (m : M) :=
  store (store m (a+16) (word (payload q).length)) (a+24) 10

def fill {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (p a : Word) (q : Request) (m : M) :=
  store (GSRpc.emit write (address p q) m (payload q)) (a+8) (word q.push.peer)

/-- Allocation failure is a normal skip. Otherwise the queue consumes the complete message. -/
def reference {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (reserve publish : M → M) (p a : Word) (q : Request) (m : M) :=
  let allocated := reserve (prepare store a q m)
  if place q = 0 then allocated else publish (fill store write p a q allocated)

end Libp2p.GSSendPartial
