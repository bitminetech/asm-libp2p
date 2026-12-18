import Models.QuicEmitARM64Calls
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

local instance : StreamHandle.ARM64.Placement := stream_handlePlacement

def Space (P : Word → Prop) (v : Invocation) (s : State) : Prop :=
  match v.job with
  | .reset r => ∀ x, MplexHeader.Span (QReset.ARM64.frame s) 64 x ∨ QReset.ARM64.QueueWrites s r x → P x
  | .reserve r => ∀ x, QEvent.ARM64.Writes s r x → P x
  | .handle => ∀ x, MplexHeader.Span (StreamHandle.ARM64.frame s) 48 x ∨
      MplexHeader.Span (StreamHandle.ARM64.output s) 8 x → P x
  | .room _ => ∀ x, ShellRoom.InBytes x (s.readReg64 .x1) 8 → P x
  | .consume _ r => ∀ x, ChunkTake.ARM64.owned s r x → P x

end Libp2p.QuicEmit.ARM64
