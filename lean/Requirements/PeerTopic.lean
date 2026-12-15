import Reference.PeerTopic

namespace Libp2p.PeerTopic

structure Valid (q : Request) : Prop where
  header : 24 ≤ q.offset
  aligned : q.offset % 8 = 0
  whole : q.count % 8 = 0
  within : cursor q ≤ q.extent
  sizeFits : q.extent < 2^64
  name : q.n ≤ 256
  peer : q.index < 2^32
  flag : q.subscribed = 0 ∨ q.subscribed = 1

def Inputs (read : Word → Word) (p topic arg : Word) (q : Request) :=
  read p = word q.extent ∧ read (p+8) = word q.offset ∧ read (p+16) = word q.count ∧
  read (topic+16) = word q.n ∧ read arg = q.handle ∧ read (arg+8) = q.subscribed

def Outcome (q : Request) :=
  q.action.length = size q ∧ (status q = 0 ↔ fits q) ∧
  40 + q.n ≤ size q ∧ size q < 40 + q.n + 8 ∧ size q % 8 = 0

end Libp2p.PeerTopic
