import Models.YamuxEmitRISCV64Space
import Requirements.YamuxEmitReceipts
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

def Loan (p : Mapping) (P : Word → Prop) (b : Word) :=
  (∀ j < 8, P (b+word j)) ∧
  ∀ j < 8, p.physical (b+word j) = p.physical b+word j

def Borrowed (p : Mapping) (P : Word → Prop) (v : Invocation) (_s : Machine) : Prop :=
  match v.job with
  | .header _ => ∀ a, (headerArgs v).output.Contains a → P a
  | .consume res t =>
    (∀ j < 8, p.physical (v.buffers.args+8+word j) = p.physical (v.buffers.args+8)+word j) ∧
    (∀ x, later v.buffers.state t x → Apart (p.physical (v.buffers.args+8)) (p.physical x)) ∧
    Loan p P (chunk_takeCall v res t).frame ∧
    ∀ j < (ChunkTake.count t).toNat, ∀ y, P y →
      p.physical (ChunkTake.source v.buffers.state t+word j) ≠ p.physical y

end Libp2p.YamuxEmit.RISCV64
