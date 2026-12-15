import Reference.TopicGet

namespace Libp2p.TopicGet

def KeyAt (read : Word → Word) (p : Word) (q : Request) :=
  ∀ j < 55, read (p + displacement j) = keyWord q j

def Outcome (q : Request) :=
  TopicFind.Outcome q ∧
  slot q = (if search q = sentinel then q.entries.findIdx? (fun e => !e.used) else none) ∧
  ∀ i, slot q = some i → i < q.entries.length ∧ q.table + i * 456 + 456 ≤ q.extent

end Libp2p.TopicGet
