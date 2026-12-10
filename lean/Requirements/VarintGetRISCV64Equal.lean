import Proofs.VarintGetRISCV64Peers

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintPut.RISCV64 (applyPeerWrites)

def requirements : Prop :=
  ∀ {p : Placement} {s : Machine} {base source extent output stop : Address}
    {bytes : List UInt8}, CallInput p s base source extent output stop bytes → KnownGPR s →
    ∃ events final, Run base stop s events final ∧ Kept s final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0 ∧
      final.mem = resultMemory p s output bytes ∧
      (∀ a, ¬OutputRegion p output a → final.mem[a.toNat]? = s.mem[a.toNat]?) ∧
      events.length ≤ 132 ∧ accesses events = callAccesses source extent output bytes ∧
      (∀ slots : List (List PeerWrite), slots.length = events.length →
        SafeBatch p base source extent output (staged bytes).length slots.flatten →
        ScheduledReturn base stop s slots events (applyPeerWrites final slots.flatten))

end Libp2p.VarintGet.RISCV64
