import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doKeepSocket (b : Boundary p s base state stop) (live : Live p s base t 32)
    {fd dom : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in20 : t.regs.get? .x20 = some (dom))
    (in10 : t.regs.get? .x10 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 32]) u ∧
      Live p s base u 33 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x20 = some (dom) ∧
      u.mem = t.mem := by
  let m32 := t
  have l32 : Live p s base m32 32 := live
  have r32_10 : m32.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m32,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have h32 := op32 b l32 r32_10
  rw [BitVec.zero_add] at h32
  let m33 := writeAdvanced base 32 m32 .x22 (fd)
  have l33 : Live p s base m33 33 := l32.written .x22 _ rfl rfl
  change Prefix p base stop state m32 [event base 32] m33 at h32
  have r33_2 : m33.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m33,m32,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have r33_9 : m33.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m33,m32,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have r33_18 : m33.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m33,m32,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have r33_19 : m33.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m33,m32,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have r33_22 : m33.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m33,m32,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  have r33_20 : m33.regs.get? .x20 = some (dom) := by
    simp (disch := decide) only [m33,m32,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in10]
  exact ⟨m33,h32,l33,r33_2,r33_9,r33_18,r33_19,r33_22,r33_20,rfl⟩

end Libp2p.ShellListen.RISCV64
