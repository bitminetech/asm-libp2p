import Proofs.DerGetX86_64
import Requirements.DerGetX86_64Equal

namespace Libp2p.DerGet.X86_64

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · exact fun os => (baseline os).reference
  · exact fun os => (baseline os).abi
  · exact fun os => (baseline os).memorySafety
  · exact fun os => (baseline os).termination
  · exact fun os => (baseline os).concurrency
  · exact fun os => (baseline os).publicTrace
  · exact fun os => (baseline os).disclosure
  · exact fun os => (baseline os).timing
  · exact fun os => (baseline os).effects

end Libp2p.DerGet.X86_64
