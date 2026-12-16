import Reference.MsProtoPut
import Reference.StreamQueue

namespace Libp2p.StreamMsProto

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

structure Request where
  heap : GSAlloc.Request
  stream : Nat
  tail : Option Nat
  pending : Nat
  entry : Nat
  bytes : List Byte

def Request.slice (q : Request) : MsProtoPut.Request := ⟨0,q.bytes⟩
def Request.frame (q : Request) := MsProtoPut.reference q.slice
def Request.queue (q : Request) : StreamQueue.Request :=
  ⟨q.heap,q.stream,q.tail,q.pending,q.frame⟩
def status (q : Request) := StreamQueue.status q.queue

def reference {M : Type} (store : M → Word → Word → M) (put : M → Word → Byte → M)
    (p out : Word) (q : Request) (m : M) :=
  StreamQueue.reference store put p out q.queue m

end Libp2p.StreamMsProto
