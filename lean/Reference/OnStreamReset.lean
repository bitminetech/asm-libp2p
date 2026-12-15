import Reference.OnStreamClose
import Reference.StreamReset

namespace Libp2p.OnStreamReset

abbrev Word := StreamReset.Word
abbrev word := StreamReset.word

structure Request where
  row : OnStreamClose.Request
  reset : StreamReset.Request

def selected (q : Request) := AppStream.lookup q.row.streams q.row.read q.row.handle
def found (q : Request) := OnStreamClose.hit q.row
instance (q : Request) : Decidable (found q) := by unfold found; infer_instance

/-- Ignore invalid handles. Only visible application streams can be reset. -/
def reference {M : Type} (store : M → Word → Word → M) (marshal : M → Word → M)
    (p : Word) (q : Request) (m : M) :=
  if selected q = 0 then m
  else StreamReset.reference store marshal p q.reset q.reset.nodes m

end Libp2p.OnStreamReset
