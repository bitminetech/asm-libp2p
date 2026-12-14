import Requirements.OnAppScoreRISCV64

noncomputable section
namespace Libp2p.OnAppScore.RISCV64
set_option maxRecDepth 14000
set_option maxHeartbeats 6200000
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]
open VarintLength.RISCV64 (patchWord)

omit peerPlacement in
def child (c : Call) (p : Mapping) (s : Machine) : Peer.RISCV64.Call :=
  ⟨leaf c.base, c.node, c.input, c.out, c.frame, c.resume, c.extent, c.geometry,
    BitVec.ofNat 64 (Slot.lookup (Peer.slotTable c.geometry) (c.header p s) (c.handle p s))⟩

omit placement peerPlacement in
def writeScore (c : Call) (p : Mapping) (s t : Machine) : Machine :=
  if c.score p s = 0#64 then t else patchWord t (p.physical (c.scoreAddress p s)) (c.bits p s)

omit placement peerPlacement in
def selection (c : Call) (p : Mapping) (s : Machine) : List (Fin 17) :=
  if c.score p s = 0#64 then [6,7] else [6,7,8,9,10,11,12]

end Libp2p.OnAppScore.RISCV64
