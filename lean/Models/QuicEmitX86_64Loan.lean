import Models.QuicEmitX86_64Space
import Requirements.QuicEmitReceipts
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

local instance : StreamHandle.X86_64.Placement := stream_handlePlacement
local instance : QReset.X86_64.Placement := qresetPlacement

def Loan (P : Word → Prop) (b : Word) :=
  ∀ a, Region b 8 a → P a

def Borrowed (P : Word → Prop) (v : Invocation) (s : Cpu) : Prop :=
  match v.job with
  | .reset _ => ∀ j, j+8 ≤ 80 → Loan P (QReset.X86_64.slot s j)
  | .reserve _ => Loan P (QEvent.X86_64.outputAddr s)
  | .handle =>
    Loan P s.regs.rdx ∧
    (∀ j : StreamHandle.X86_64.StackWord, j.val < 4 → Loan P (StreamHandle.X86_64.slot s j)) ∧
    (s.mem.readSize .d (s.regs.rdi + StreamHandle.inputOffset v.q.pick)).setWidth 32 = v.q.generation
  | .room _ => Loan P s.regs.rsi
  | .consume _ t =>
    Loan P (ChunkTake.X86_64.frame s) ∧
    ∀ j < (ChunkTake.count t).toNat, ¬P (ChunkTake.source v.buffers.state t+word j)

end Libp2p.QuicEmit.X86_64
