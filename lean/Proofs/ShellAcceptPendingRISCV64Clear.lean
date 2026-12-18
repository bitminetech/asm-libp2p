import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doClear (b : Boundary p s base state stop) (live : Live p s base t 47)
    {q : Request} {j : Nat} {fd : Address} (valid : Valid q) (extent : q.extent = state.request.extent)
    (space : 56 ≤ q.room)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (state.request.listener))
    (in20 : t.regs.get? .x20 = some ((state.slot j)))
    (in21 : t.regs.get? .x21 = some ((state.events+word q.cursor)))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 47 (some (((state.events+word q.cursor)+24#64),8)),event base 48 (some (((state.events+word q.cursor)+32#64),8)),event base 49 (some (((state.events+word q.cursor)+40#64),8)),event base 50 (some (((state.events+word q.cursor)+48#64),8))]) u ∧
      Live p s base u 51 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (state.request.listener) ∧
      u.regs.get? .x20 = some ((state.slot j)) ∧
      u.regs.get? .x21 = some ((state.events+word q.cursor)) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.mem = (store p (store p (store p (store p t ((state.events+word q.cursor)+24#64) (0#64)) ((state.events+word q.cursor)+32#64) (0#64)) ((state.events+word q.cursor)+40#64) (0#64)) ((state.events+word q.cursor)+48#64) (0#64)).mem := by
  let m47 := t
  have l47 : Live p s base m47 47 := live
  have r47_21 : m47.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m47,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot47 : Slot state ((state.events+word q.cursor)+24#64) := (recordSlot b valid extent space 24 (by decide) (by decide))
  have h47 := store_prefix b slot47 47 l47 (word := 0#64) (ptr := (state.events+word q.cursor))
    (.Regidx 0) (.Regidx 21) 24 rfl rfl
    (fun u regs => reg21 u _ (prep_read r47_21 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe47 _ _ _ r47_21] at h47
  let m48 := stored 47 base (p.physical ((state.events+word q.cursor)+24#64)) (0#64) m47
  have l48 : Live p s base m48 48 := l47.stored_next b slot47 _ rfl
  have mem47 := stored_memory (p:=p) (t:=m47) 47 base ((state.events+word q.cursor)+24#64) (0#64) (show m47.mem = t.mem from rfl)
  have r48_21 : m48.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m48,m47,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot48 : Slot state ((state.events+word q.cursor)+32#64) := (recordSlot b valid extent space 32 (by decide) (by decide))
  have h48 := store_prefix b slot48 48 l48 (word := 0#64) (ptr := (state.events+word q.cursor))
    (.Regidx 0) (.Regidx 21) 32 rfl rfl
    (fun u regs => reg21 u _ (prep_read r48_21 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe48 _ _ _ r48_21] at h48
  let m49 := stored 48 base (p.physical ((state.events+word q.cursor)+32#64)) (0#64) m48
  have l49 : Live p s base m49 49 := l48.stored_next b slot48 _ rfl
  have mem48 := stored_memory (p:=p) (t:=m48) 48 base ((state.events+word q.cursor)+32#64) (0#64) mem47
  have r49_21 : m49.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m49,m48,m47,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot49 : Slot state ((state.events+word q.cursor)+40#64) := (recordSlot b valid extent space 40 (by decide) (by decide))
  have h49 := store_prefix b slot49 49 l49 (word := 0#64) (ptr := (state.events+word q.cursor))
    (.Regidx 0) (.Regidx 21) 40 rfl rfl
    (fun u regs => reg21 u _ (prep_read r49_21 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe49 _ _ _ r49_21] at h49
  let m50 := stored 49 base (p.physical ((state.events+word q.cursor)+40#64)) (0#64) m49
  have l50 : Live p s base m50 50 := l49.stored_next b slot49 _ rfl
  have mem49 := stored_memory (p:=p) (t:=m49) 49 base ((state.events+word q.cursor)+40#64) (0#64) mem48
  have r50_21 : m50.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m50,m49,m48,m47,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot50 : Slot state ((state.events+word q.cursor)+48#64) := (recordSlot b valid extent space 48 (by decide) (by decide))
  have h50 := store_prefix b slot50 50 l50 (word := 0#64) (ptr := (state.events+word q.cursor))
    (.Regidx 0) (.Regidx 21) 48 rfl rfl
    (fun u regs => reg21 u _ (prep_read r50_21 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe50 _ _ _ r50_21] at h50
  let m51 := stored 50 base (p.physical ((state.events+word q.cursor)+48#64)) (0#64) m50
  have l51 : Live p s base m51 51 := l50.stored_next b slot50 _ rfl
  have mem50 := stored_memory (p:=p) (t:=m50) 50 base ((state.events+word q.cursor)+48#64) (0#64) mem49
  have r51_2 : m51.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r51_9 : m51.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r51_18 : m51.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r51_19 : m51.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r51_20 : m51.regs.get? .x20 = some ((state.slot j)) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r51_21 : m51.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r51_22 : m51.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  exact ⟨m51,h47.append (h48.append (h49.append (h50))),l51,r51_2,r51_9,r51_18,r51_19,r51_20,r51_21,r51_22,mem50⟩

end Libp2p.ShellAcceptPending.RISCV64
