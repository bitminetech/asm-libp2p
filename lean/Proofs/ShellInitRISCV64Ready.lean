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

theorem doReady (b : Boundary p s base state stop) (live : Live p s base t 37)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in11 : t.regs.get? .x11 = some (state.ctx))
    (cap : 264 ≤ state.size.toNat)
    : ∃ u, Prefix p base stop state t (readyTrace base state) u ∧
      Live p s base u 39 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x10 = some (0#64) ∧
      u.mem = (store p t (state.ctx+72#64) (0#64)).mem := by
  let m37 := t
  have l37 : Live p s base m37 37 := live
  have r37_11 : m37.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m37,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11]
  have slot37 : Slot state (state.ctx+72#64) := (dataSlot b 72 (by omega) (by decide))
  have h37 := store_prefix b slot37 37 l37 (word := 0#64) (ptr := state.ctx)
    (.Regidx 0) (.Regidx 11) 72 rfl rfl
    (fun u regs => reg11 u _ (prep_read r37_11 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe37 _ _ _ r37_11] at h37
  let m38 := stored 37 base (p.physical (state.ctx+72#64)) (0#64) m37
  have l38 : Live p s base m38 38 := l37.stored_next b slot37 _ rfl
  have mem37 := stored_memory (p:=p) (t:=m37) 37 base (state.ctx+72#64) (0#64) (show m37.mem = t.mem from rfl)
  have h38 := constant_prefix b l38.stable l38.image 38 l38.pc (.Regidx 10) .x10 (by decide) rfl 0 rfl put10
  rw [observe_quiet _ _ _ (by decide)] at h38
  let m39 := writeAdvanced base 38 m38 .x10 (0#64)
  have l39 : Live p s base m39 39 := l38.written .x10 _ rfl rfl
  change Prefix p base stop state m38 [event base 38] m39 at h38
  have r39_2 : m39.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m39,m38,m37,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11]
  have r39_10 : m39.regs.get? .x10 = some (0#64) := by
    simp (disch := decide) only [m39,m38,m37,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11]
  exact ⟨m39,h37.append (h38),l39,r39_2,r39_10,mem37⟩

end Libp2p.ShellInit.RISCV64
