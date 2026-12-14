import Requirements.KeepOutboundRISCV64

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


def CanChange (c : Call) (p : Mapping) (a : Address) : Prop :=
  (∃ i : Fin 16, ∃ k < 8, a = p.physical (c.slot i) + BitVec.ofNat 64 k) ∨
  (∃ i < c.input.peers.length, ∃ k < 4, a = p.physical (c.cell i) + BitVec.ofNat 64 k)

def Outside (c : Call) (p : Mapping) (s t : Machine) :=
  ∀ a, ¬ CanChange c p a → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (ev : Observation) : Prop :=
  ∀ w a n, ev.data = some (w,a,n) →
    (∃ i : Fin 16, a = c.slot i ∧ n = 8) ∨
    (∃ i < c.input.peers.length, a = c.cell i ∧ n = 4) ∨
    (w = false ∧ n = 8 ∧ (Span (stateRegion c) a 8 ∨ Span (limitsRegion c) a 8))

end Libp2p.KeepOutbound.RISCV64
