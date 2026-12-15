import Proofs.DerDecodeReference
import Proofs.DerDecodeARM64
import Requirements.DerDecodeARM64Equal

namespace Libp2p.DerDecode.ARM64

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · exact ⟨@accepted_agrees, @ethlib_accepted, fun os => (baseline os).reference⟩
  · exact fun os => (baseline os).abi
  · exact fun os => (baseline os).memorySafety
  · exact fun os => (baseline os).termination
  · exact fun os => (baseline os).concurrency
  · exact fun os => (baseline os).publicTrace
  · exact fun os => (baseline os).disclosure
  · exact fun os => (baseline os).timing
  · exact fun os => (baseline os).effects

end Libp2p.DerDecode.ARM64
