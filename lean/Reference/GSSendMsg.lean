import Reference.GSRpc
import Reference.GSPush

namespace Libp2p.GSSendMsg
open EthLib.Networking.Encoding.Protobuf

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := GSRpc.word

structure Request where
  topic : Word
  name : List Byte
  dataOff : Word
  content : List Byte
  heap : GSAlloc.Request
  push : GSPush.Request

def count (q : Request) := word q.name.length
def topicSlot (p : Word) (q : Request) := p + q.topic
def source (p : Word) (q : Request) := topicSlot p q + 32

def record (field : UInt64) (xs : List Byte) : List Byte :=
  (PBHead.wire field (UInt64.ofNat xs.length)).map UInt8.toBitVec ++ xs

def inner (q : Request) := word q.content.length
def dataPtr (p : Word) (q : Request) := p + q.dataOff
def payload (q : Request) := record 2 q.content ++ record 4 q.name
def rpc (q : Request) : GSRpc.Request := ⟨q.heap, word (payload q).length, 2⟩
def place (q : Request) := GSRpc.place (rpc q)
def address (p : Word) (q : Request) := p + place q

def prepare {M : Type} (store : M → Word → Word → M) (a : Word) (q : Request) (m : M) :=
  store (store m (a+16) (word (payload q).length)) (a+24) 2

def fill {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (p a : Word) (q : Request) (m : M) :=
  store (GSRpc.emit write (address p q) m (payload q)) (a+8) (word q.push.peer)

/-- Allocation failure is a normal skip. Otherwise the queue consumes the complete message. -/
def reference {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (reserve publish : M → M) (p a : Word) (q : Request) (m : M) :=
  let allocated := reserve (prepare store a q m)
  if place q = 0 then allocated else publish (fill store write p a q allocated)

end Libp2p.GSSendMsg
