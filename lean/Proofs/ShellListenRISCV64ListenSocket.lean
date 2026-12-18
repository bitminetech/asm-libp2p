import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doListenSocket (b : Boundary p s base state stop) (live : Live p s base t 63)
    {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 63,event base 64,event base 65]) u ∧
      Live p s base u 66 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.regs.get? .x11 = some (1024#64) ∧
      u.regs.get? .x17 = some (201#64) ∧
      u.mem = t.mem := by
  let m63 := t
  have l63 : Live p s base m63 63 := live
  have r63_22 : m63.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m63,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h63 := op63 b l63 r63_22
  rw [BitVec.add_zero] at h63
  let m64 := writeAdvanced base 63 m63 .x10 (fd)
  have l64 : Live p s base m64 64 := l63.written .x10 _ rfl rfl
  change Prefix p base stop state m63 [event base 63] m64 at h63
  have h64 := op64 b l64
  let m65 := writeAdvanced base 64 m64 .x11 (1024#64)
  have l65 : Live p s base m65 65 := l64.written .x11 _ rfl rfl
  change Prefix p base stop state m64 [event base 64] m65 at h64
  have h65 := op65 b l65
  let m66 := writeAdvanced base 65 m65 .x17 (201#64)
  have l66 : Live p s base m66 66 := l65.written .x17 _ rfl rfl
  change Prefix p base stop state m65 [event base 65] m66 at h65
  have r66_2 : m66.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m66,m65,m64,m63,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r66_9 : m66.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m66,m65,m64,m63,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r66_18 : m66.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m66,m65,m64,m63,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r66_19 : m66.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m66,m65,m64,m63,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r66_22 : m66.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m66,m65,m64,m63,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r66_10 : m66.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m66,m65,m64,m63,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r66_11 : m66.regs.get? .x11 = some (1024#64) := by
    simp (disch := decide) only [m66,m65,m64,m63,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r66_17 : m66.regs.get? .x17 = some (201#64) := by
    simp (disch := decide) only [m66,m65,m64,m63,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  exact ⟨m66,h63.append (h64.append (h65)),l66,r66_2,r66_9,r66_18,r66_19,r66_22,r66_10,r66_11,r66_17,rfl⟩

end Libp2p.ShellListen.RISCV64
