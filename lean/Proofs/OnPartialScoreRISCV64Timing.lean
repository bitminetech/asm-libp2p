import Requirements.OnPartialScoreRISCV64Equal

namespace Libp2p.OnPartialScore.RISCV64

theorem timing : sites.all (fun s => timingSafe s.scalar) = true := by decide +kernel

end Libp2p.OnPartialScore.RISCV64
