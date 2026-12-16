import Reference.GSRpc
import Reference.GSPush

namespace Libp2p.GSSendExt
open EthLib.Networking.Encoding.Protobuf

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := GSRpc.word

structure Request where
  enabled : Word
  heap : GSAlloc.Request
  push : GSPush.Request

def payload : List Byte :=
  (PBHead.wire 6 2 ++ encodeKey 10 0 ++ VarintPut.reference 1).map UInt8.toBitVec

theorem wire : payload = [50,2,80,1] := by decide +kernel

def rpc (q : Request) : GSRpc.Request := ⟨q.heap, word payload.length, 3⟩
def place (q : Request) := GSRpc.place (rpc q)
def address (p : Word) (q : Request) := p + place q

def prepare {M : Type} (store : M → Word → Word → M) (a : Word) (m : M) :=
  store (store m (a+16) (word payload.length)) (a+24) 3

def fill {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (p a : Word) (q : Request) (m : M) :=
  store (GSRpc.emit write (address p q) m payload) (a+8) (word q.push.peer)

/-- A disabled advertisement does nothing. Allocation failure is a normal
skip. Otherwise the queue consumes the complete control record. -/
def reference {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (reserve publish : M → M) (p a : Word) (q : Request) (m : M) :=
  if q.enabled = 0 then m else
    let allocated := reserve (prepare store a m)
    if place q = 0 then allocated else publish (fill store write p a q allocated)

end Libp2p.GSSendExt
