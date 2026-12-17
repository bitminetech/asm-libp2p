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

theorem doRecord (b : Boundary p s base state stop) (live : Live p s base t 31)
    {a d : Address} {n : Nat}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in11 : t.regs.get? .x11 = some (state.ctx))
    (in15 : t.regs.get? .x15 = some (noneSocket))
    (in16 : t.regs.get? .x16 = some (a))
    (in17 : t.regs.get? .x17 = some (word (n+1)))
    (in14 : t.regs.get? .x14 = some (d))
    (dec : word (n+1) + 18446744073709551615#64 = word n)
    (sl0 : Slot state a)
    (sl16 : Slot state (a+16)) (sl24 : Slot state (a+24))
    : ∃ u, Prefix p base stop state t ([event base 31 (some (a,8)),event base 32 (some ((a+16#64),8)),event base 33 (some ((a+24#64),8)),event base 34,event base 35]) u ∧
      Live p s base u 36 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x11 = some (state.ctx) ∧
      u.regs.get? .x15 = some (noneSocket) ∧
      u.regs.get? .x16 = some (a + d) ∧
      u.regs.get? .x17 = some (word n) ∧
      u.regs.get? .x14 = some (d) ∧
      u.mem = (store p (store p (store p t a (noneSocket)) (a+16#64) (0#64)) (a+24#64) (0#64)).mem := by
  let m31 := t
  have l31 : Live p s base m31 31 := live
  have r31_16 : m31.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have r31_15 : m31.regs.get? .x15 = some (noneSocket) := by
    simp (disch := decide) only [m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have slot31 : Slot state a := sl0
  have h31 := store_prefix b slot31 31 l31 (word := noneSocket) (ptr := a)
    (.Regidx 15) (.Regidx 16) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg16 u _ (prep_read r31_16 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read r31_15 regs (by decide)))
  rw [observe31 _ _ _ r31_16] at h31
  let m32 := stored 31 base (p.physical a) (noneSocket) m31
  have l32 : Live p s base m32 32 := l31.stored_next b slot31 _ rfl
  have mem31 := stored_memory (p:=p) (t:=m31) 31 base a (noneSocket) (show m31.mem = t.mem from rfl)
  change Prefix p base stop state m31 [event base 31 (some (a,8))] m32 at h31
  have r32_16 : m32.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have slot32 : Slot state (a+16#64) := sl16
  have h32 := store_prefix b slot32 32 l32 (word := 0#64) (ptr := a)
    (.Regidx 0) (.Regidx 16) 16 rfl rfl
    (fun u regs => reg16 u _ (prep_read r32_16 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe32 _ _ _ r32_16] at h32
  let m33 := stored 32 base (p.physical (a+16#64)) (0#64) m32
  have l33 : Live p s base m33 33 := l32.stored_next b slot32 _ rfl
  have mem32 := stored_memory (p:=p) (t:=m32) 32 base (a+16#64) (0#64) mem31
  have r33_16 : m33.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have slot33 : Slot state (a+24#64) := sl24
  have h33 := store_prefix b slot33 33 l33 (word := 0#64) (ptr := a)
    (.Regidx 0) (.Regidx 16) 24 rfl rfl
    (fun u regs => reg16 u _ (prep_read r33_16 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe33 _ _ _ r33_16] at h33
  let m34 := stored 33 base (p.physical (a+24#64)) (0#64) m33
  have l34 : Live p s base m34 34 := l33.stored_next b slot33 _ rfl
  have mem33 := stored_memory (p:=p) (t:=m33) 33 base (a+24#64) (0#64) mem32
  have r34_16 : m34.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have r34_14 : m34.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have h34 := op34 b l34 r34_16 r34_14
  let m35 := writeAdvanced base 34 m34 .x16 (a + d)
  have l35 : Live p s base m35 35 := l34.written .x16 _ rfl rfl
  change Prefix p base stop state m34 [event base 34] m35 at h34
  have r35_17 : m35.regs.get? .x17 = some (word (n+1)) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have h35 := op35 b l35 r35_17
  rw [dec] at h35
  let m36 := writeAdvanced base 35 m35 .x17 (word n)
  have l36 : Live p s base m36 36 := l35.written .x17 _ rfl rfl
  change Prefix p base stop state m35 [event base 35] m36 at h35
  have r36_2 : m36.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have r36_11 : m36.regs.get? .x11 = some (state.ctx) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have r36_15 : m36.regs.get? .x15 = some (noneSocket) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have r36_16 : m36.regs.get? .x16 = some (a + d) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have r36_17 : m36.regs.get? .x17 = some (word n) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  have r36_14 : m36.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,invoked,read_put,read_put_other,in2,in11,in15,in16,in17,in14]
  exact ⟨m36,h31.append (h32.append (h33.append (h34.append (h35)))),l36,r36_2,r36_11,r36_15,r36_16,r36_17,r36_14,mem33⟩

end Libp2p.ShellInit.RISCV64
