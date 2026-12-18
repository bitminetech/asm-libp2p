import Requirements.OnPartialSendRISCV64Equal

namespace Libp2p.OnPartialSend.RISCV64

theorem timing : sites.all (fun s => timingSafe s.scalar) = true := by decide +kernel

end Libp2p.OnPartialSend.RISCV64
