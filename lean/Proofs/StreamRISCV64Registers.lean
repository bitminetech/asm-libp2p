import Proofs.StreamRISCV64Fetch
import Requirements.StreamRISCV64
import Proofs.WakeAtRISCV64RAM
import Proofs.ConnHandleRISCV64Registers

namespace Libp2p.Stream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)

variable [placement : Placement]

theorem prepare_read {base : Address} {s : Machine} {i : Fin 15} {reg : Register}
    (other : reg ≠ .nextPC) :
    (prepare base i s).regs.get? reg = s.regs.get? reg :=
  read_put_other _ _ _ _ other

def advanceRegister (base : Address) (i : Fin 15) (s : Machine) (reg : Register)
    (value : RegisterType reg) : Machine :=
  put (put (prepare base i s) reg value) .PC (sequential base i)

end Libp2p.Stream.RISCV64
