import Proofs.PeerScoreRISCV64Scratch
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


private theorem converted (fn : Word → Word × BehaviourPenalty.Exceptions) :
    (fun x => (Binary64.rounded (fn x)).2) = (fun x => (fn x).1) := rfl

theorem convertedValue :
    (fun x => (asFloat x).2) = PeerScore.Binary64.convert :=
  converted BehaviourPenalty.roundedCount

end Libp2p.PeerScore.RISCV64
