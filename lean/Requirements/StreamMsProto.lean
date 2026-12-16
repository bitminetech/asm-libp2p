import Reference.StreamMsProto
import Requirements.StreamQueue

namespace Libp2p.StreamMsProto

structure Valid (q : Request) : Prop where
  slice : MsProtoPut.Valid q.slice
  queue : StreamQueue.Valid q.queue
  aligned : q.entry % 8 = 0
  place : q.heap.start + 16 ≤ q.entry ∧ q.entry + 136 ≤ q.heap.extent
  reserved : ∀ k pos, GSAlloc.Available q.heap k pos →
    q.entry + 136 ≤ q.heap.start + pos ∨ q.heap.start + pos + 2^k ≤ q.entry

def Inputs (load : Word → Word) (p a : Word) (q : Request) :=
  load a = word q.stream ∧ load (a+8) = word q.entry ∧
  load (p+word q.entry) = word q.bytes.length

def Correct (q : Request) :=
  q.frame = (VarintPut.reference (UInt64.ofNat (q.bytes.length+1))).map UInt8.toBitVec ++ q.bytes ++ [10] ∧
  q.frame.length ≤ 131 ∧ StreamQueue.Correct q.queue

end Libp2p.StreamMsProto
