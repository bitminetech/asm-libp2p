import Proofs.ShellInitRISCV64Memory
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open ShellLayout (Params rounded stride entriesOffset pollOffset)

theorem doLeave (b : Boundary p s base state stop) (live : Live p s base t 39)
    {rc : Word}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in10 : t.regs.get? .x10 = some (rc))
    (val39 : mappedBytes (p.view t) (state.frame+56#64) 8 = stop)
    : ∃ u, Prefix p base stop state t (leaveTrace base state) u ∧
      Stable p s u ∧ u.regs.get? .PC = some stop ∧
      u.regs.get? .x1 = some (stop) ∧
      u.regs.get? .x2 = some (state.sp) ∧
      u.regs.get? .x10 = some (rc) ∧
      u.mem = t.mem := by
  let m39 := t
  have l39 : Live p s base m39 39 := live
  have r39_2 : m39.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have h39 := field_prefix b l39.stable l39.image 39 l39.pc
    (ptr := state.frame) (address := (state.frame+56#64)) (.Regidx 1) (.Regidx 2) 56 rfl rfl
    (loan := (.stack 56 (by decide) (by decide))) (scratch b 56 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r39_2 regs (by decide))) .x1 rfl (by decide) put1
  have v39 : mappedBytes (p.view m39) (state.frame+56#64) 8 = stop := val39
  rw [v39, observe39 _ _ _ r39_2] at h39
  let m40 := writeAdvanced base 39 m39 .x1 (stop)
  have l40 : Live p s base m40 40 := l39.written .x1 _ rfl rfl
  change Prefix p base stop state m39 [event base 39 (some ((state.frame+56#64),8))] m40 at h39
  have r40_2 : m40.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have h40 := op40 b l40 r40_2
  have back : state.frame + 64#64 = state.sp := by simp [Args.frame,BitVec.sub_add_cancel]
  rw [back] at h40
  let m41 := writeAdvanced base 40 m40 .x2 (state.sp)
  have l41 : Live p s base m41 41 := l40.written .x2 _ rfl rfl
  change Prefix p base stop state m40 [event base 40] m41 at h40
  have r41_1 : m41.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have h41 := return_prefix b 41 rfl l41.stable l41.image l41.pc r41_1
  rw [observe_quiet _ _ _ (by decide)] at h41
  let m42 := jumpAdvanced base 41 m41 stop
  have l42 : Stable p s m42 := stable_jump l41.stable
  have r42_1 : m42.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have r42_2 : m42.regs.get? .x2 = some (state.sp) := by
    simp (disch := decide) only [m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  have r42_10 : m42.regs.get? .x10 = some (rc) := by
    simp (disch := decide) only [m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in10]
  exact ⟨m42,h39.append (h40.append (h41)),l42,read_put _ _ _,r42_1,r42_2,r42_10,rfl⟩

end Libp2p.ShellInit.RISCV64
