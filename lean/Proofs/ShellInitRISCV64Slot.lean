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

theorem doSlot (b : Boundary p s base state stop) (live : Live p s base t 14)
    {a : Address} {n : Nat}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in11 : t.regs.get? .x11 = some (state.ctx))
    (in15 : t.regs.get? .x15 = some (noneSocket))
    (in16 : t.regs.get? .x16 = some (a))
    (in17 : t.regs.get? .x17 = some (word (n+1)))
    (dec : word (n+1) + 18446744073709551615#64 = word n)
    (sl0 : Slot state a)
    : ∃ u, Prefix p base stop state t ([event base 14 (some (a,8)),event base 15,event base 16]) u ∧
      Live p s base u 17 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x11 = some (state.ctx) ∧
      u.regs.get? .x15 = some (noneSocket) ∧
      u.regs.get? .x16 = some (a + 8#64) ∧
      u.regs.get? .x17 = some (word n) ∧
      u.mem = (store p t a (noneSocket)).mem := by
  let m14 := t
  have l14 : Live p s base m14 14 := live
  have r14_16 : m14.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m14,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17]
  have r14_15 : m14.regs.get? .x15 = some (noneSocket) := by
    simp (disch := decide) only [m14,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17]
  have slot14 : Slot state a := sl0
  have h14 := store_prefix b slot14 14 l14 (word := noneSocket) (ptr := a)
    (.Regidx 15) (.Regidx 16) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg16 u _ (prep_read r14_16 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read r14_15 regs (by decide)))
  rw [observe14 _ _ _ r14_16] at h14
  let m15 := stored 14 base (p.physical a) (noneSocket) m14
  have l15 : Live p s base m15 15 := l14.stored_next b slot14 _ rfl
  have mem14 := stored_memory (p:=p) (t:=m14) 14 base a (noneSocket) (show m14.mem = t.mem from rfl)
  change Prefix p base stop state m14 [event base 14 (some (a,8))] m15 at h14
  have r15_16 : m15.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m15,m14,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17]
  have h15 := op15 b l15 r15_16
  let m16 := writeAdvanced base 15 m15 .x16 (a + 8#64)
  have l16 : Live p s base m16 16 := l15.written .x16 _ rfl rfl
  change Prefix p base stop state m15 [event base 15] m16 at h15
  have r16_17 : m16.regs.get? .x17 = some (word (n+1)) := by
    simp (disch := decide) only [m16,m15,m14,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17]
  have h16 := op16 b l16 r16_17
  rw [dec] at h16
  let m17 := writeAdvanced base 16 m16 .x17 (word n)
  have l17 : Live p s base m17 17 := l16.written .x17 _ rfl rfl
  change Prefix p base stop state m16 [event base 16] m17 at h16
  have r17_2 : m17.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m17,m16,m15,m14,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17]
  have r17_11 : m17.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m17,m16,m15,m14,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17]
  have r17_15 : m17.regs.get? .x15 = some (noneSocket) := by
    simp (disch := decide) only [m17,m16,m15,m14,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17]
  have r17_16 : m17.regs.get? .x16 = some (a + 8#64) := by
    simp (disch := decide) only [m17,m16,m15,m14,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17]
  have r17_17 : m17.regs.get? .x17 = some (word n) := by
    simp (disch := decide) only [m17,m16,m15,m14,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17]
  exact ⟨m17,h14.append (h15.append (h16)),l17,r17_2,r17_11,r17_15,r17_16,r17_17,mem14⟩

end Libp2p.ShellInit.RISCV64
