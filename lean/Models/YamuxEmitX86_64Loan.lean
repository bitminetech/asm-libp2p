import Models.YamuxEmitX86_64Space
import Requirements.YamuxEmitReceipts
namespace Libp2p.YamuxEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

def Loan (P : Word → Prop) (b : Word) :=
  ∀ a, Region b 8 a → P a

def Borrowed (P : Word → Prop) (v : Invocation) (s : Cpu) : Prop :=
  match v.job with
  | .header _ => ∀ j < 12, P (s.regs.r8+word j)
  | .consume _ t =>
    Apart (v.buffers.args+8) (ChunkTake.X86_64.frame s) ∧
    (∀ x, later v.buffers.state t x → Apart (v.buffers.args+8) x) ∧
    Loan P (ChunkTake.X86_64.frame s) ∧
    ∀ j < (ChunkTake.count t).toNat, ¬P (ChunkTake.source v.buffers.state t+word j)

end Libp2p.YamuxEmit.X86_64
