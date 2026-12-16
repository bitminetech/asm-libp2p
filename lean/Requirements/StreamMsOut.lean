import Reference.StreamMsOut
import Requirements.StreamQueue

namespace Libp2p.StreamMsOut

structure Valid (q : Request) : Prop where
  slice : MsPut.Valid q.slice
  queue : StreamQueue.Valid q.queue

def Inputs (load : Word → Word) (a : Word) (q : Request) :=
  load a = word q.stream ∧ load (a+8) = word q.bytes.length

def Correct (q : Request) :=
  q.frame = (VarintPut.reference (UInt64.ofNat (q.bytes.length))).map UInt8.toBitVec ++ q.bytes ∧
  q.frame.length ≤ 136 ∧ StreamQueue.Correct q.queue

end Libp2p.StreamMsOut
