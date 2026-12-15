import Requirements.DerDecodeReference
import Requirements.DerDecodeRISCV64Baseline

namespace Libp2p.DerDecode.RISCV64

def requirements : Discv5.Baseline.Requirements :=
  { Libp2p.DerDecode.requirements registered with
    reference := AcceptedAgrees ∧ EthlibAccepted ∧ (Libp2p.DerDecode.requirements registered).reference }

end Libp2p.DerDecode.RISCV64
