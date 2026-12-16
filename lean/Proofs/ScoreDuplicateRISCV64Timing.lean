import Requirements.ScoreDuplicateRISCV64Equal

namespace Libp2p.ScoreDuplicate.RISCV64

theorem timing : sites.all (fun s => timingSafe s.scalar) = true := by decide +kernel

end Libp2p.ScoreDuplicate.RISCV64
