import Proofs.FanoutClearTopicRISCV64Setup
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000


theorem Entry.closedRetire {c : Call} {p : Mapping} {s t written : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 39)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (effect : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      (QEvent.RISCV64.executeScalar (siteAt i).scalar).run
        (applyPeerWrites (prepare c.base i t) writes) =
        .ok (.Retire_Success ()) (applyPeerWrites written writes))
    (target : Address) (next : written.regs.get? .nextPC = some target) :
    ClosedStep c p t (put written .PC target) (observed c.base (siteAt i) t) := by
  intro writes safe
  have st := stable.trans (Stable.peers t writes (fun w hw => (safe w hw).1))
  have code := loaded.peers e writes safe
  have act := effect writes safe
  rw [← prepare_peers] at act
  rw [← observed_peers c.base i t writes, ← put_peers]
  exact e.retire st code i (by rw [applyPeerWrites_regs,pc]) act _
    (by rw [applyPeerWrites_regs,next])

end Libp2p.FanoutClearTopic.RISCV64
