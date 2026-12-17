import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doTick (b : Boundary p s base state stop) (live : Live p s base t 29)
    {a d : Address} {n : Nat}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in16 : t.regs.get? .x16 = some (a))
    (in17 : t.regs.get? .x17 = some (word (n+1)))
    (in14 : t.regs.get? .x14 = some (d))
    (dec : word (n+1) + 18446744073709551615#64 = word n)
    : ∃ u, Prefix p base stop state t ([event base 29]) u ∧
      Live p s base u 30 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x16 = some (a) ∧
      u.regs.get? .x17 = some (word n) ∧
      u.regs.get? .x14 = some (d) ∧
      u.mem = t.mem := by
  let m29 := t
  have l29 : Live p s base m29 29 := live
  have r29_17 : m29.regs.get? .x17 = some (word (n+1)) := by
    simp (disch := decide) only [m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14]
  have h29 := op29 b l29 r29_17
  rw [dec] at h29
  let m30 := writeAdvanced base 29 m29 .x17 (word n)
  have l30 : Live p s base m30 30 := l29.written .x17 _ rfl rfl
  change Prefix p base stop state m29 [event base 29] m30 at h29
  have r30_2 : m30.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14]
  have r30_16 : m30.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14]
  have r30_17 : m30.regs.get? .x17 = some (word n) := by
    simp (disch := decide) only [m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14]
  have r30_14 : m30.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14]
  exact ⟨m30,h29,l30,r30_2,r30_16,r30_17,r30_14,rfl⟩

end Libp2p.ShellClose.RISCV64
