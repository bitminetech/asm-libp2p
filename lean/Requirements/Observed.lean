import Proofs.Baseline
import Reference.Observed

namespace Libp2p.Observed

open Discv5.Baseline (Address Region)

def buffers (address selector output : Address) : List Region :=
  [⟨address, 32⟩, ⟨selector, 8⟩, ⟨output, 32⟩]

/-- The trusted caller keeps the aligned, disjoint borrows valid until return. -/
def BufferEntry (address selector output : Address) : Prop :=
  let regions := buffers address selector output
  (∀ r ∈ regions, r.Valid ∧ r.base.toNat % 8 = 0) ∧ regions.Pairwise Region.Disjoint

def ReferenceBridge : Prop :=
  ∀ family quic ip port (width : ip.length = ipWidth family),
    wire family quic ip port = Multiformats.Multiaddr.toBytes (address family quic ip port width)

end Libp2p.Observed
