import Reference.OnTopicParams

namespace Libp2p.OnTopicParams

def KeyAt (read : Word → Word) (p : Word) (q : Request) :=
  ∀ j < 55, read (p + displacement j) = keyWord q j

def FlagsAt (read : Word → Word) (state : Word) (q : Request) :=
  ∀ i < q.entries.length, read (record state q i+8) = q.flags i

def Outcome (q : Request) :=
  TopicFind.Outcome q.toRequest ∧
  slot q = (if search q = sentinel then q.entries.findIdx? (fun e => !e.used) else none) ∧
  ∀ i, slot q = some i → i < q.entries.length ∧ q.table + i * 456 + 456 ≤ q.extent

end Libp2p.OnTopicParams
