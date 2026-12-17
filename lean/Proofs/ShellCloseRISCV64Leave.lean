import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doLeave (b : Boundary p s base state stop) (live : Live p s base t 38)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (val39 : mappedBytes (p.view t) (state.frame+56#64) 8 = stop)
    : ∃ u, Prefix p base stop state t ([event base 38,event base 39 (some ((state.frame+56#64),8)),event base 40,event base 41]) u ∧
      Stable p s u ∧ u.regs.get? .PC = some stop ∧
      u.regs.get? .x1 = some (stop) ∧
      u.regs.get? .x2 = some (state.sp) ∧
      u.regs.get? .x10 = some (0#64) ∧
      u.mem = t.mem := by
  let m38 := t
  have l38 : Live p s base m38 38 := live
  have h38 := constant_prefix b l38.stable l38.image 38 l38.pc (.Regidx 10) .x10 (by decide) rfl 0 rfl put10
  rw [observe_quiet _ _ _ (by decide)] at h38
  let m39 := writeAdvanced base 38 m38 .x10 (0#64)
  have l39 : Live p s base m39 39 := l38.written .x10 _ rfl rfl
  change Prefix p base stop state m38 [event base 38] m39 at h38
  have r39_2 : m39.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have h39 := field_prefix b l39.stable l39.image 39 l39.pc
    (ptr := state.frame) (address := (state.frame+56#64)) (.Regidx 1) (.Regidx 2) 56 rfl rfl
    (loan := (.wordAt (scratch b 56 (by decide) (by decide)))) (scratch b 56 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r39_2 regs (by decide))) .x1 rfl (by decide) put1
  have v39 : mappedBytes (p.view m39) (state.frame+56#64) 8 = stop := val39
  rw [v39, observe39 _ _ _ r39_2] at h39
  let m40 := writeAdvanced base 39 m39 .x1 (stop)
  have l40 : Live p s base m40 40 := l39.written .x1 _ rfl rfl
  change Prefix p base stop state m39 [event base 39 (some ((state.frame+56#64),8))] m40 at h39
  have r40_2 : m40.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have h40 := op40 b l40 r40_2
  have back : state.frame + 64#64 = state.sp := by simp [Args.frame,BitVec.sub_add_cancel]
  rw [back] at h40
  let m41 := writeAdvanced base 40 m40 .x2 (state.sp)
  have l41 : Live p s base m41 41 := l40.written .x2 _ rfl rfl
  change Prefix p base stop state m40 [event base 40] m41 at h40
  have r41_1 : m41.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have h41 := return_prefix b 41 rfl l41.stable l41.image l41.pc r41_1
  rw [observe_quiet _ _ _ (by decide)] at h41
  let m42 := jumpAdvanced base 41 m41 stop
  have l42 : Stable p s m42 := stable_jump l41.stable
  have r42_1 : m42.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have r42_2 : m42.regs.get? .x2 = some (state.sp) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have r42_10 : m42.regs.get? .x10 = some (0#64) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  exact ⟨m42,h38.append (h39.append (h40.append (h41))),l42,read_put _ _ _,r42_1,r42_2,r42_10,rfl⟩

end Libp2p.ShellClose.RISCV64
