import Models.QuicEmitRISCV64Calls
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

local instance : StreamHandle.RISCV64.Placement := stream_handlePlacement
local instance : QReset.RISCV64.Placement := qresetPlacement

def Space (p : Mapping) (P : Word → Prop) (v : Invocation) (_s : Machine) : Prop :=
  match v.job with
  | .reset r => ∀ x, QReset.RISCV64.AllowedPhysical (qresetCall v r) p x → ∃ a, P a ∧ x = p.physical a
  | .reserve r => ∀ x, QEvent.RISCV64.WritablePhysical (qeventCall v r) p x → ∃ a, P a ∧ x = p.physical a
  | .handle => ∀ x, (stream_handleCall v).frame.Contains x ∨ (stream_handleCall v).out.Contains x → P x
  | .room _ => ∀ i < 8, ∃ a, P a ∧ p.physical v.buffers.args + word i = p.physical a
  | .consume res r => ∀ x, (chunk_takeCall v res r).owned x → P x

end Libp2p.QuicEmit.RISCV64
