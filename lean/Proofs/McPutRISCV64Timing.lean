import Requirements.McPutRISCV64Equal

namespace Libp2p.McPut.RISCV64

theorem timing : sites.all (fun s => timingSafe s.scalar) = true := by decide +kernel

end Libp2p.McPut.RISCV64
