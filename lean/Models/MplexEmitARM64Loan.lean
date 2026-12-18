import Models.MplexEmitARM64Space
import Requirements.MplexEmitReceipts
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Loan (P : Word → Prop) (b : Word) :=
  ∀ a, Contains b 8 a → P a

def Borrowed (P : Word → Prop) (v : Invocation) (s : State) : Prop :=
  match v.job with
  | .header _ => ∀ a, (MplexHeader.ARM64.MayWrite s a) → P a
  | .consume _ t =>
    (∀ x, later v.buffers.state t x → Apart (v.buffers.args+8) x) ∧
    Loan P (ChunkTake.ARM64.frame s) ∧ Loan P (ChunkTake.ARM64.frame s+8) ∧
    ∀ j < (ChunkTake.count t).toNat, ¬P (ChunkTake.source v.buffers.state t+word j)

end Libp2p.MplexEmit.ARM64
