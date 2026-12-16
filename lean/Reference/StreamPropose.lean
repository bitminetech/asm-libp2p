import Reference.StreamMsOut
import Reference.StreamMsProto
import Reference.GsProposal
import Reference.StreamQueue

namespace Libp2p.StreamPropose

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

structure Request where
  heap : GSAlloc.Request
  stream : Nat
  tail : Option Nat
  pending : Nat
  proposals : Nat
  index : Nat
  v12 : Word
  v13 : Word
  bytes : List Byte

def Request.version (q : Request) := GsProposal.select q.v12 q.v13 (word q.index)
def Request.message (q : Request) := ((GsProposal.bytes q.version).take 15).map UInt8.toBitVec
def Request.entry (q : Request) := q.index * 136 + q.proposals
def Request.app (q : Request) : StreamMsProto.Request :=
  ⟨q.heap,q.stream,q.tail,q.pending,q.entry,q.bytes⟩
def Request.gossip (q : Request) : StreamMsOut.Request :=
  ⟨q.heap,q.stream,q.tail,q.pending,q.message⟩

def status (q : Request) :=
  if q.proposals = 0 then StreamMsOut.status q.gossip else StreamMsProto.status q.app

def reference {M : Type} (store : M → Word → Word → M) (put : M → Word → Byte → M)
    (p out : Word) (q : Request) (m : M) :=
  if q.proposals = 0 then StreamMsOut.reference store put p out q.gossip m
  else StreamMsProto.reference store put p out q.app m

end Libp2p.StreamPropose
