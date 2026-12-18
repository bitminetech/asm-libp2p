import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doAddress (b : Boundary p s base state stop) (live : Live p s base t 81)
    {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 81,event base 82,event base 83]) u ∧
      Live p s base u 84 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x10 = some ((state.frame + 64#64)) ∧
      u.regs.get? .x11 = some ((state.frame + 192#64)) ∧
      u.regs.get? .x12 = some ((state.result + 16#64)) ∧
      u.mem = t.mem := by
  let m81 := t
  have l81 : Live p s base m81 81 := live
  have r81_2 : m81.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m81,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h81 := op81 b l81 r81_2
  let m82 := writeAdvanced base 81 m81 .x10 ((state.frame + 64#64))
  have l82 : Live p s base m82 82 := l81.written .x10 _ rfl rfl
  change Prefix p base stop state m81 [event base 81] m82 at h81
  have r82_2 : m82.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m82,m81,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h82 := op82 b l82 r82_2
  let m83 := writeAdvanced base 82 m82 .x11 ((state.frame + 192#64))
  have l83 : Live p s base m83 83 := l82.written .x11 _ rfl rfl
  change Prefix p base stop state m82 [event base 82] m83 at h82
  have r83_19 : m83.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m83,m82,m81,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h83 := op83 b l83 r83_19
  let m84 := writeAdvanced base 83 m83 .x12 ((state.result + 16#64))
  have l84 : Live p s base m84 84 := l83.written .x12 _ rfl rfl
  change Prefix p base stop state m83 [event base 83] m84 at h83
  have r84_2 : m84.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m84,m83,m82,m81,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r84_9 : m84.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m84,m83,m82,m81,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r84_18 : m84.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m84,m83,m82,m81,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r84_19 : m84.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m84,m83,m82,m81,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r84_22 : m84.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m84,m83,m82,m81,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r84_10 : m84.regs.get? .x10 = some ((state.frame + 64#64)) := by
    simp (disch := decide) only [m84,m83,m82,m81,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r84_11 : m84.regs.get? .x11 = some ((state.frame + 192#64)) := by
    simp (disch := decide) only [m84,m83,m82,m81,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r84_12 : m84.regs.get? .x12 = some ((state.result + 16#64)) := by
    simp (disch := decide) only [m84,m83,m82,m81,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  exact ⟨m84,h81.append (h82.append (h83)),l84,r84_2,r84_9,r84_18,r84_19,r84_22,r84_10,r84_11,r84_12,rfl⟩

end Libp2p.ShellBind.RISCV64
