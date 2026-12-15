import Requirements.StreamRemoteFin

namespace Libp2p.StreamRemoteFin

/-- Internal FIN continuation with the generated stream handle in a register. -/
def RegisterInputs (load : Word → Word) (stream actions handle : Word) (q : Request) :=
  load (stream+24) = q.flags ∧ load (stream+32) = q.kind ∧
  load actions = word q.extent ∧ load (actions+8) = word q.offset ∧
  load (actions+16) = word q.count ∧ handle = q.handle

end Libp2p.StreamRemoteFin
