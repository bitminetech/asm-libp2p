import Models.QuicEmitARM64Space
import Requirements.QuicEmitReceipts
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

local instance : StreamHandle.ARM64.Placement := stream_handlePlacement

def Loan (P : Word → Prop) (b : Word) :=
  ∀ a, Contains b 8 a → P a

def Borrowed (P : Word → Prop) (v : Invocation) (s : State) : Prop :=
  match v.job with
  | .reset _ => ∀ j, j < 8 → Loan P (QReset.ARM64.slot s j)
  | .reserve _ => Loan P (QEvent.ARM64.outputAddr s)
  | .handle =>
    Loan P (StreamHandle.ARM64.output s) ∧
    (∀ j : StreamHandle.ARM64.StackWord, j.val < 5 → Loan P (StreamHandle.ARM64.slot s j)) ∧
    (s.mem.read64 (StreamHandle.ARM64.node s + StreamHandle.inputOffset v.q.pick)).setWidth 32 = v.q.generation
  | .room _ => Loan P (s.readReg64 .x1)
  | .consume _ t =>
    Loan P (ChunkTake.ARM64.frame s) ∧ Loan P (ChunkTake.ARM64.frame s+8) ∧
    ∀ j < (ChunkTake.count t).toNat, ¬P (ChunkTake.source v.buffers.state t+word j)

end Libp2p.QuicEmit.ARM64
