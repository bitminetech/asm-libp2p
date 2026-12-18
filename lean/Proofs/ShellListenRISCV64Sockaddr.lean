import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doSockaddr (b : Boundary p s base state stop) (live : Live p s base t 53)
    {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 53,event base 54,event base 55]) u ∧
      Live p s base u 56 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x10 = some (state.input) ∧
      u.regs.get? .x11 = some ((state.frame + 64#64)) ∧
      u.regs.get? .x12 = some ((state.frame + 192#64)) ∧
      u.mem = t.mem := by
  let m53 := t
  have l53 : Live p s base m53 53 := live
  have r53_18 : m53.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m53,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h53 := op53 b l53 r53_18
  rw [BitVec.add_zero] at h53
  let m54 := writeAdvanced base 53 m53 .x10 (state.input)
  have l54 : Live p s base m54 54 := l53.written .x10 _ rfl rfl
  change Prefix p base stop state m53 [event base 53] m54 at h53
  have r54_2 : m54.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m54,m53,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h54 := op54 b l54 r54_2
  let m55 := writeAdvanced base 54 m54 .x11 ((state.frame + 64#64))
  have l55 : Live p s base m55 55 := l54.written .x11 _ rfl rfl
  change Prefix p base stop state m54 [event base 54] m55 at h54
  have r55_2 : m55.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m55,m54,m53,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h55 := op55 b l55 r55_2
  let m56 := writeAdvanced base 55 m55 .x12 ((state.frame + 192#64))
  have l56 : Live p s base m56 56 := l55.written .x12 _ rfl rfl
  change Prefix p base stop state m55 [event base 55] m56 at h55
  have r56_2 : m56.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m56,m55,m54,m53,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r56_9 : m56.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m56,m55,m54,m53,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r56_18 : m56.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m56,m55,m54,m53,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r56_19 : m56.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m56,m55,m54,m53,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r56_22 : m56.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m56,m55,m54,m53,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r56_10 : m56.regs.get? .x10 = some (state.input) := by
    simp (disch := decide) only [m56,m55,m54,m53,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r56_11 : m56.regs.get? .x11 = some ((state.frame + 64#64)) := by
    simp (disch := decide) only [m56,m55,m54,m53,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r56_12 : m56.regs.get? .x12 = some ((state.frame + 192#64)) := by
    simp (disch := decide) only [m56,m55,m54,m53,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  exact ⟨m56,h53.append (h54.append (h55)),l56,r56_2,r56_9,r56_18,r56_19,r56_22,r56_10,r56_11,r56_12,rfl⟩

end Libp2p.ShellListen.RISCV64
