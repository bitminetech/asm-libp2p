import Proofs.ShellAcceptPendingRISCV64Branches
import Proofs.ShellAcceptPendingRISCV64Ops
import Proofs.ShellAcceptPendingRISCV64Store



namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 9200
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

def store (p : Placement) (s : Machine) (address value : Address) :=
  patchWord s (p.physical address) value

theorem stored_memory {p : Placement} {t u : Machine} (i : Fin 74)
    (base output word : Address) (mem : t.mem = u.mem) :
    (stored i base (p.physical output) word t).mem = (store p u output word).mem :=
  patchWord_mem_congr (prepared base i t) u _ _ mem

end Libp2p.ShellAcceptPending.RISCV64
