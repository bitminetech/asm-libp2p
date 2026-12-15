import Requirements.LowS

namespace Libp2p.LowS

/-- The adapter computes the same unsigned scalar as the independent requirements. -/
def ReferenceExpected : Prop :=
  ∀ s : Nat, (normalize s).map Fin.val = required s

end Libp2p.LowS
