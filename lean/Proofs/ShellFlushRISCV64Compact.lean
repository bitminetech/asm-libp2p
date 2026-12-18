import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doCompact (b : Boundary p s base state stop) (live : Live p s base t 38)
    {sent : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in20 : t.regs.get? .x20 = some (word state.used))
    (in19 : t.regs.get? .x19 = some (sent))
    (in21 : t.regs.get? .x21 = some (0#64))
    : ∃ u, Prefix p base stop state t ([event base 38,event base 39,event base 40 (some ((state.frame+112),8)),event base 41 (some (((state.frame+112)+8#64),8)),event base 42 (some (((state.frame+112)+16#64),8)),event base 43 (some (((state.frame+112)+24#64),8)),event base 44 (some (((state.frame+112)+32#64),8)),event base 45,event base 46 (some (((state.frame+112)+40#64),8)),event base 47,event base 48]) u ∧
      Live p s base u 49 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some ((word state.used - sent)) ∧
      u.regs.get? .x19 = some (sent) ∧
      u.regs.get? .x21 = some (0#64) ∧
      u.regs.get? .x10 = some ((state.frame + 112#64)) ∧
      u.regs.get? .x11 = some ((state.frame + 112#64)) ∧
      u.regs.get? .x12 = some ((state.ctx + 32#64)) ∧
      u.mem = (store p (store p (store p (store p (store p (store p t (state.frame+112) (1#64)) ((state.frame+112)+8#64) (0#64)) ((state.frame+112)+16#64) (word state.used)) ((state.frame+112)+24#64) (sent)) ((state.frame+112)+32#64) (0#64)) ((state.frame+112)+40#64) ((word state.used - sent))).mem := by
  let m38 := t
  have l38 : Live p s base m38 38 := live
  have r38_2 : m38.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h38 := op38 b l38 r38_2
  let m39 := writeAdvanced base 38 m38 .x10 ((state.frame + 112#64))
  have l39 : Live p s base m39 39 := l38.written .x10 _ rfl rfl
  change Prefix p base stop state m38 [event base 38] m39 at h38
  have h39 := op39 b l39
  let m40 := writeAdvanced base 39 m39 .x5 (1#64)
  have l40 : Live p s base m40 40 := l39.written .x5 _ rfl rfl
  change Prefix p base stop state m39 [event base 39] m40 at h39
  have r40_10 : m40.regs.get? .x10 = some ((state.frame + 112#64)) := by
    simp (disch := decide) only [m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r40_5 : m40.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have slot40 : Slot state (state.frame+112) := (by simpa [word] using scratch b 112 (by decide) (by decide))
  have h40 := store_prefix b slot40 40 l40 (word := 1#64) (ptr := (state.frame + 112#64))
    (.Regidx 5) (.Regidx 10) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg10 u _ (prep_read r40_10 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r40_5 regs (by decide)))
  rw [observe40 _ _ _ r40_10] at h40
  let m41 := stored 40 base (p.physical (state.frame+112)) (1#64) m40
  have l41 : Live p s base m41 41 := l40.stored_next b slot40 _ rfl
  have mem40 := stored_memory (p:=p) (t:=m40) 40 base (state.frame+112) (1#64) (show m40.mem = t.mem from rfl)
  change Prefix p base stop state m40 [event base 40 (some ((state.frame+112),8))] m41 at h40
  have r41_10 : m41.regs.get? .x10 = some ((state.frame + 112#64)) := by
    simp (disch := decide) only [m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have slot41 : Slot state ((state.frame+112)+8#64) := (by rw [BitVec.add_assoc];exact scratch b 120 (by decide) (by decide))
  have h41 := store_prefix b slot41 41 l41 (word := 0#64) (ptr := (state.frame + 112#64))
    (.Regidx 0) (.Regidx 10) 8 rfl rfl
    (fun u regs => reg10 u _ (prep_read r41_10 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe41 _ _ _ r41_10] at h41
  let m42 := stored 41 base (p.physical ((state.frame+112)+8#64)) (0#64) m41
  have l42 : Live p s base m42 42 := l41.stored_next b slot41 _ rfl
  have mem41 := stored_memory (p:=p) (t:=m41) 41 base ((state.frame+112)+8#64) (0#64) mem40
  have r42_10 : m42.regs.get? .x10 = some ((state.frame + 112#64)) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r42_20 : m42.regs.get? .x20 = some (word state.used) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have slot42 : Slot state ((state.frame+112)+16#64) := (by rw [BitVec.add_assoc];exact scratch b 128 (by decide) (by decide))
  have h42 := store_prefix b slot42 42 l42 (word := word state.used) (ptr := (state.frame + 112#64))
    (.Regidx 20) (.Regidx 10) 16 rfl rfl
    (fun u regs => reg10 u _ (prep_read r42_10 regs (by decide)))
    (fun u regs => reg20 u _ (prep_read r42_20 regs (by decide)))
  rw [observe42 _ _ _ r42_10] at h42
  let m43 := stored 42 base (p.physical ((state.frame+112)+16#64)) (word state.used) m42
  have l43 : Live p s base m43 43 := l42.stored_next b slot42 _ rfl
  have mem42 := stored_memory (p:=p) (t:=m42) 42 base ((state.frame+112)+16#64) (word state.used) mem41
  have r43_10 : m43.regs.get? .x10 = some ((state.frame + 112#64)) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r43_19 : m43.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have slot43 : Slot state ((state.frame+112)+24#64) := (by rw [BitVec.add_assoc];exact scratch b 136 (by decide) (by decide))
  have h43 := store_prefix b slot43 43 l43 (word := sent) (ptr := (state.frame + 112#64))
    (.Regidx 19) (.Regidx 10) 24 rfl rfl
    (fun u regs => reg10 u _ (prep_read r43_10 regs (by decide)))
    (fun u regs => reg19 u _ (prep_read r43_19 regs (by decide)))
  rw [observe43 _ _ _ r43_10] at h43
  let m44 := stored 43 base (p.physical ((state.frame+112)+24#64)) (sent) m43
  have l44 : Live p s base m44 44 := l43.stored_next b slot43 _ rfl
  have mem43 := stored_memory (p:=p) (t:=m43) 43 base ((state.frame+112)+24#64) (sent) mem42
  have r44_10 : m44.regs.get? .x10 = some ((state.frame + 112#64)) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have slot44 : Slot state ((state.frame+112)+32#64) := (by rw [BitVec.add_assoc];exact scratch b 144 (by decide) (by decide))
  have h44 := store_prefix b slot44 44 l44 (word := 0#64) (ptr := (state.frame + 112#64))
    (.Regidx 0) (.Regidx 10) 32 rfl rfl
    (fun u regs => reg10 u _ (prep_read r44_10 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe44 _ _ _ r44_10] at h44
  let m45 := stored 44 base (p.physical ((state.frame+112)+32#64)) (0#64) m44
  have l45 : Live p s base m45 45 := l44.stored_next b slot44 _ rfl
  have mem44 := stored_memory (p:=p) (t:=m44) 44 base ((state.frame+112)+32#64) (0#64) mem43
  have r45_20 : m45.regs.get? .x20 = some (word state.used) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r45_19 : m45.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h45 := op45 b l45 r45_20 r45_19
  let m46 := writeAdvanced base 45 m45 .x20 ((word state.used - sent))
  have l46 : Live p s base m46 46 := l45.written .x20 _ rfl rfl
  change Prefix p base stop state m45 [event base 45] m46 at h45
  have r46_10 : m46.regs.get? .x10 = some ((state.frame + 112#64)) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r46_20 : m46.regs.get? .x20 = some ((word state.used - sent)) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have slot46 : Slot state ((state.frame+112)+40#64) := (by rw [BitVec.add_assoc];exact scratch b 152 (by decide) (by decide))
  have h46 := store_prefix b slot46 46 l46 (word := (word state.used - sent)) (ptr := (state.frame + 112#64))
    (.Regidx 20) (.Regidx 10) 40 rfl rfl
    (fun u regs => reg10 u _ (prep_read r46_10 regs (by decide)))
    (fun u regs => reg20 u _ (prep_read r46_20 regs (by decide)))
  rw [observe46 _ _ _ r46_10] at h46
  let m47 := stored 46 base (p.physical ((state.frame+112)+40#64)) ((word state.used - sent)) m46
  have l47 : Live p s base m47 47 := l46.stored_next b slot46 _ rfl
  have mem46 := stored_memory (p:=p) (t:=m46) 46 base ((state.frame+112)+40#64) ((word state.used - sent)) mem44
  have r47_10 : m47.regs.get? .x10 = some ((state.frame + 112#64)) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h47 := op47 b l47 r47_10
  rw [BitVec.add_zero] at h47
  let m48 := writeAdvanced base 47 m47 .x11 ((state.frame + 112#64))
  have l48 : Live p s base m48 48 := l47.written .x11 _ rfl rfl
  change Prefix p base stop state m47 [event base 47] m48 at h47
  have r48_9 : m48.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h48 := op48 b l48 r48_9
  let m49 := writeAdvanced base 48 m48 .x12 ((state.ctx + 32#64))
  have l49 : Live p s base m49 49 := l48.written .x12 _ rfl rfl
  change Prefix p base stop state m48 [event base 48] m49 at h48
  have r49_2 : m49.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r49_9 : m49.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r49_18 : m49.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r49_20 : m49.regs.get? .x20 = some ((word state.used - sent)) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r49_19 : m49.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r49_21 : m49.regs.get? .x21 = some (0#64) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r49_10 : m49.regs.get? .x10 = some ((state.frame + 112#64)) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r49_11 : m49.regs.get? .x11 = some ((state.frame + 112#64)) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r49_12 : m49.regs.get? .x12 = some ((state.ctx + 32#64)) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  exact ⟨m49,h38.append (h39.append (h40.append (h41.append (h42.append (h43.append (h44.append (h45.append (h46.append (h47.append (h48)))))))))),l49,r49_2,r49_9,r49_18,r49_20,r49_19,r49_21,r49_10,r49_11,r49_12,mem46⟩

end Libp2p.ShellFlush.RISCV64
