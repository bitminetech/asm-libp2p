import Models.QuicEmitX86_64Calls
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

local instance : StreamHandle.X86_64.Placement := stream_handlePlacement
local instance : QReset.X86_64.Placement := qresetPlacement

def Space (P : Word → Prop) (v : Invocation) (s : Cpu) : Prop :=
  match v.job with
  | .reset r => ∀ x, MplexHeader.Span (QReset.X86_64.stack s) 88 x ∨ QReset.X86_64.QueueWrites s r x → P x
  | .reserve r => ∀ x, QEvent.X86_64.WriteAllowed s r x → P x
  | .handle => ∀ x, MplexHeader.Span (StreamHandle.X86_64.privateStack s) 64 x ∨
      MplexHeader.Span s.regs.rdx 8 x → P x
  | .room _ => ∀ x, ShellRoom.InBytes x s.regs.rsi 8 → P x
  | .consume _ r => ∀ x, ChunkTake.X86_64.owned s r x → P x

end Libp2p.QuicEmit.X86_64
