import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doKeepSocket (b : Boundary p s base state stop) (live : Live p s base t 33)
    {fd dom : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in20 : t.regs.get? .x20 = some (dom))
    (in10 : t.regs.get? .x10 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 33]) u ∧
      Live p s base u 34 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x20 = some (dom) ∧
      u.mem = t.mem := by
  let m33 := t
  have l33 : Live p s base m33 33 := live
  have r33_10 : m33.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have h33 := op33 b l33 r33_10
  rw [BitVec.zero_add] at h33
  let m34 := writeAdvanced base 33 m33 .x22 (fd)
  have l34 : Live p s base m34 34 := l33.written .x22 _ rfl rfl
  change Prefix p base stop state m33 [event base 33] m34 at h33
  have r34_2 : m34.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have r34_9 : m34.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have r34_18 : m34.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have r34_19 : m34.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have r34_22 : m34.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have r34_20 : m34.regs.get? .x20 = some (dom) := by
    simp (disch := decide) only [m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  exact ⟨m34,h33,l34,r34_2,r34_9,r34_18,r34_19,r34_22,r34_20,rfl⟩

end Libp2p.ShellBind.RISCV64
