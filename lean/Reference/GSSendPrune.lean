import Reference.GSRpc
import Reference.GSPush

namespace Libp2p.GSSendPrune
open EthLib.Networking.Encoding.Protobuf

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := GSRpc.word

structure Request where
  topic : Word
  name : List Byte
  seconds : Word
  heap : GSAlloc.Request
  push : GSPush.Request

def count (q : Request) := word q.name.length
def topicSlot (p : Word) (q : Request) := p + q.topic
def source (p : Word) (q : Request) := topicSlot p q + 32

def record (field : UInt64) (xs : List Byte) : List Byte :=
  (PBHead.wire field (UInt64.ofNat xs.length)).map UInt8.toBitVec ++ xs

def backoff (q : Request) :=
  (encodeRecord ⟨3, .varint (UInt64.ofBitVec q.seconds)⟩).map UInt8.toBitVec
def prune (q : Request) := record 1 q.name ++ backoff q
def inner (q : Request) := word (prune q).length
def payload (q : Request) := record 4 (prune q)
def rpc (q : Request) : GSRpc.Request := ⟨q.heap, word (payload q).length, 3⟩
def place (q : Request) := GSRpc.place (rpc q)
def address (p : Word) (q : Request) := p + place q

def prepare {M : Type} (store : M → Word → Word → M) (a : Word) (q : Request) (m : M) :=
  store (store (store m (a+56) (inner q)) (a+16) (word (payload q).length)) (a+24) 3

def fill {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (p a : Word) (q : Request) (m : M) :=
  store (GSRpc.emit write (address p q) m (payload q)) (a+8) (word q.push.peer)

/-- Allocation failure is a normal skip. Otherwise the queue consumes the complete control record. -/
def reference {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (reserve publish : M → M) (p a : Word) (q : Request) (m : M) :=
  let allocated := reserve (prepare store a q m)
  if place q = 0 then allocated else publish (fill store write p a q allocated)

end Libp2p.GSSendPrune
