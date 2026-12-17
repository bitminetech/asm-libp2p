import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doCheck (b : Boundary p s base state stop) (live : Live p s base t 19)
    {a d fd n : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in16 : t.regs.get? .x16 = some (a))
    (in17 : t.regs.get? .x17 = some (n))
    (in14 : t.regs.get? .x14 = some (d))
    (in10 : t.regs.get? .x10 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 19]) u ∧
      Live p s base u 20 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x16 = some (a) ∧
      u.regs.get? .x17 = some (n) ∧
      u.regs.get? .x14 = some (d) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.regs.get? .x15 = some (fd + 1#64) ∧
      u.mem = t.mem := by
  let m19 := t
  have l19 : Live p s base m19 19 := live
  have r19_10 : m19.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have h19 := op19 b l19 r19_10
  let m20 := writeAdvanced base 19 m19 .x15 (fd + 1#64)
  have l20 : Live p s base m20 20 := l19.written .x15 _ rfl rfl
  change Prefix p base stop state m19 [event base 19] m20 at h19
  have r20_2 : m20.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r20_16 : m20.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r20_17 : m20.regs.get? .x17 = some (n) := by
    simp (disch := decide) only [m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r20_14 : m20.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r20_10 : m20.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r20_15 : m20.regs.get? .x15 = some (fd + 1#64) := by
    simp (disch := decide) only [m20,m19,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  exact ⟨m20,h19,l20,r20_2,r20_16,r20_17,r20_14,r20_10,r20_15,rfl⟩

end Libp2p.ShellClose.RISCV64
