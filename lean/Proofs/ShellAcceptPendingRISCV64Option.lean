import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doOption (b : Boundary p s base state stop) (live : Live p s base t 39)
    {q : Request} {j : Nat} {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (state.request.listener))
    (in20 : t.regs.get? .x20 = some ((state.slot j)))
    (in21 : t.regs.get? .x21 = some ((state.events+word q.cursor)))
    (in10 : t.regs.get? .x10 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 39,event base 40,event base 41,event base 42 (some ((state.frame+200#64),8)),event base 43,event base 44,event base 45]) u ∧
      Live p s base u 46 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (state.request.listener) ∧
      u.regs.get? .x20 = some ((state.slot j)) ∧
      u.regs.get? .x21 = some ((state.events+word q.cursor)) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.regs.get? .x11 = some (6#64) ∧
      u.regs.get? .x12 = some (1#64) ∧
      u.regs.get? .x13 = some ((state.frame + 200#64)) ∧
      u.regs.get? .x14 = some (4#64) ∧
      u.regs.get? .x17 = some (208#64) ∧
      u.mem = (store p t (state.frame+200#64) (1#64)).mem := by
  let m39 := t
  have l39 : Live p s base m39 39 := live
  have r39_10 : m39.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have h39 := op39 b l39 r39_10
  rw [BitVec.add_zero] at h39
  let m40 := writeAdvanced base 39 m39 .x22 (fd)
  have l40 : Live p s base m40 40 := l39.written .x22 _ rfl rfl
  change Prefix p base stop state m39 [event base 39] m40 at h39
  have h40 := op40 b l40
  let m41 := writeAdvanced base 40 m40 .x11 (6#64)
  have l41 : Live p s base m41 41 := l40.written .x11 _ rfl rfl
  change Prefix p base stop state m40 [event base 40] m41 at h40
  have h41 := op41 b l41
  let m42 := writeAdvanced base 41 m41 .x12 (1#64)
  have l42 : Live p s base m42 42 := l41.written .x12 _ rfl rfl
  change Prefix p base stop state m41 [event base 41] m42 at h41
  have r42_2 : m42.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r42_12 : m42.regs.get? .x12 = some (1#64) := by
    simp (disch := decide) only [m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have slot42 : Slot state (state.frame+200#64) := (scratch b 200 (by decide) (by decide))
  have h42 := store_prefix b slot42 42 l42 (word := 1#64) (ptr := state.frame)
    (.Regidx 12) (.Regidx 2) 200 rfl rfl
    (fun u regs => reg2 u _ (prep_read r42_2 regs (by decide)))
    (fun u regs => reg12 u _ (prep_read r42_12 regs (by decide)))
  rw [observe42 _ _ _ r42_2] at h42
  let m43 := stored 42 base (p.physical (state.frame+200#64)) (1#64) m42
  have l43 : Live p s base m43 43 := l42.stored_next b slot42 _ rfl
  have mem42 := stored_memory (p:=p) (t:=m42) 42 base (state.frame+200#64) (1#64) (show m42.mem = t.mem from rfl)
  have r43_2 : m43.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have h43 := op43 b l43 r43_2
  let m44 := writeAdvanced base 43 m43 .x13 ((state.frame + 200#64))
  have l44 : Live p s base m44 44 := l43.written .x13 _ rfl rfl
  change Prefix p base stop state m43 [event base 43] m44 at h43
  have h44 := op44 b l44
  let m45 := writeAdvanced base 44 m44 .x14 (4#64)
  have l45 : Live p s base m45 45 := l44.written .x14 _ rfl rfl
  change Prefix p base stop state m44 [event base 44] m45 at h44
  have h45 := op45 b l45
  let m46 := writeAdvanced base 45 m45 .x17 (208#64)
  have l46 : Live p s base m46 46 := l45.written .x17 _ rfl rfl
  change Prefix p base stop state m45 [event base 45] m46 at h45
  have r46_2 : m46.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_9 : m46.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_18 : m46.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_19 : m46.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_20 : m46.regs.get? .x20 = some ((state.slot j)) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_21 : m46.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_22 : m46.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_10 : m46.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_11 : m46.regs.get? .x11 = some (6#64) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_12 : m46.regs.get? .x12 = some (1#64) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_13 : m46.regs.get? .x13 = some ((state.frame + 200#64)) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_14 : m46.regs.get? .x14 = some (4#64) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r46_17 : m46.regs.get? .x17 = some (208#64) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  exact ⟨m46,h39.append (h40.append (h41.append (h42.append (h43.append (h44.append (h45)))))),l46,r46_2,r46_9,r46_18,r46_19,r46_20,r46_21,r46_22,r46_10,r46_11,r46_12,r46_13,r46_14,r46_17,mem42⟩

end Libp2p.ShellAcceptPending.RISCV64
