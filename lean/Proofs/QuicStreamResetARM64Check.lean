import Proofs.StreamRemoteFinReference
import Proofs.QuicStreamResetARM64Memory
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.QuicStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


def Check (b : Word) (s : State) (q : Request) :=
  let u := roll b s (path q)
  Located b s (path q) ∧ trace b s (path q) = entry b s q ∧
  u.pc = (if matched q then b-4480 else b+132) ∧ u.status = .Running ∧ ptr u = ptr s ∧ arg u = arg s ∧ actions u = actions s ∧ u.sp = frame s ∧
  u.readReg64 .x29 = frame s ∧ u.readReg64 .lr = (if matched q then b+132 else s.readReg64 .lr) ∧
  u.mem = (if matched q then pending s q else pair s) ∧
  ambient u = ambient {s with sp := frame s} ∧ StreamReset.ARM64.Kept s u

end Libp2p.QuicStreamReset.ARM64
