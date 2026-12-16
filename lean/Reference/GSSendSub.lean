import Reference.GSRpc
import Reference.GSPush

namespace Libp2p.GSSendSub
open EthLib.Networking.Encoding.Protobuf

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := GSRpc.word

structure Request where
  topic : Word
  name : List Byte
  subscribe : Bool
  flags : Word
  heap : GSAlloc.Request
  push : GSPush.Request

def count (q : Request) := word q.name.length
def topicSlot (p : Word) (q : Request) := p + q.topic
def source (p : Word) (q : Request) := topicSlot p q + 32

def record (field : UInt64) (xs : List Byte) : List Byte :=
  (PBHead.wire field (UInt64.ofNat xs.length)).map UInt8.toBitVec ++ xs

def flag (b : Bool) : Word := if b then 1 else 0
def inner (q : Request) := flag q.subscribe
def wants (q : Request) := q.subscribe && q.flags.getLsbD 2
def sends (q : Request) := q.subscribe && q.flags.getLsbD 3

def boolean (field : Nat) (b : Bool) :=
  (encodeRecord ⟨field, .varint (UInt64.ofBitVec (flag b))⟩).map UInt8.toBitVec

def optionBytes (field : Nat) (b : Bool) : List Byte :=
  if b then boolean field true else []

def extras (q : Request) := optionBytes 3 (wants q) ++ optionBytes 4 (sends q)
def payload (q : Request) := boolean 1 q.subscribe ++ (record 2 q.name ++ extras q)
def rpc (q : Request) : GSRpc.Request := ⟨q.heap, word (payload q).length, 1⟩
def place (q : Request) := GSRpc.place (rpc q)
def address (p : Word) (q : Request) := p + place q

def prepare {M : Type} (store : M → Word → Word → M) (a : Word) (q : Request) (m : M) :=
  store (store m (a+16) (word (payload q).length)) (a+24) 1

def fill {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (p a : Word) (q : Request) (m : M) :=
  store (GSRpc.emit write (address p q) m (payload q)) (a+8) (word q.push.peer)

/-- Allocation failure is a normal skip. Otherwise the queue consumes the complete subscription. -/
def reference {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (reserve publish : M → M) (p a : Word) (q : Request) (m : M) :=
  let allocated := reserve (prepare store a q m)
  if place q = 0 then allocated else publish (fill store write p a q allocated)

end Libp2p.GSSendSub
