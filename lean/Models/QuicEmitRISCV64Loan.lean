import Models.QuicEmitRISCV64Space
import Requirements.QuicEmitReceipts
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

local instance : StreamHandle.RISCV64.Placement := stream_handlePlacement
local instance : QReset.RISCV64.Placement := qresetPlacement

def Loan (p : Mapping) (P : Word → Prop) (b : Word) :=
  (∀ j < 8, P (b+word j)) ∧
  ∀ j < 8, p.physical (b+word j) = p.physical b+word j

def Borrowed (p : Mapping) (P : Word → Prop) (v : Invocation) (s : Machine) : Prop :=
  match v.job with
  | .reset r => ∀ j, j+8 ≤ 48 → Loan p P ((qresetCall v r).slot j)
  | .reserve _ => Loan p P (v.buffers.args+16)
  | .handle =>
    (∀ x, (stream_handleCall v).frame.Contains x → P x) ∧
    (∀ x, (stream_handleCall v).out.Contains x → P x) ∧
    (mappedBytes (p.view s) (v.buffers.state + StreamHandle.inputOffset v.q.pick) 8).setWidth 32 = v.q.generation
  | .room _ => Loan p P v.buffers.args
  | .consume res t =>
    Loan p P (chunk_takeCall v res t).frame ∧
    ∀ j < (ChunkTake.count t).toNat, ∀ y, P y →
      p.physical (ChunkTake.source v.buffers.state t+word j) ≠ p.physical y

end Libp2p.QuicEmit.RISCV64
