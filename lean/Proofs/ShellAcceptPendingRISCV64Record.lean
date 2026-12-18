import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doRecord (b : Boundary p s base state stop) (live : Live p s base t 55)
    {q : Request} {j : Nat} {fd : Address} (valid : Valid q) (extent : q.extent = state.request.extent)
    (space : 56 ≤ q.room) (hj : j < 16)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (state.request.listener))
    (in20 : t.regs.get? .x20 = some ((state.slot j)))
    (in21 : t.regs.get? .x21 = some ((state.events+word q.cursor)))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 55 (some ((state.slot j),8)),event base 56,event base 57 (some ((state.events+word q.cursor),8)),event base 58,event base 59 (some (((state.events+word q.cursor)+8#64),8)),event base 60 (some (((state.events+word q.cursor)+16#64),8))]) u ∧
      Live p s base u 61 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (state.request.listener) ∧
      u.regs.get? .x6 = some (56#64) ∧
      u.mem = (store p (store p (store p (store p t (state.slot j) (fd)) (state.events+word q.cursor) (56#64)) ((state.events+word q.cursor)+8#64) (1#64)) ((state.events+word q.cursor)+16#64) (fd)).mem := by
  let m55 := t
  have l55 : Live p s base m55 55 := live
  have r55_20 : m55.regs.get? .x20 = some ((state.slot j)) := by
    simp (disch := decide) only [m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r55_22 : m55.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot55 : Slot state (state.slot j) := (pendingSlot b hj)
  have h55 := store_prefix b slot55 55 l55 (word := fd) (ptr := (state.slot j))
    (.Regidx 22) (.Regidx 20) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg20 u _ (prep_read r55_20 regs (by decide)))
    (fun u regs => reg22 u _ (prep_read r55_22 regs (by decide)))
  rw [observe55 _ _ _ r55_20] at h55
  let m56 := stored 55 base (p.physical (state.slot j)) (fd) m55
  have l56 : Live p s base m56 56 := l55.stored_next b slot55 _ rfl
  have mem55 := stored_memory (p:=p) (t:=m55) 55 base (state.slot j) (fd) (show m55.mem = t.mem from rfl)
  change Prefix p base stop state m55 [event base 55 (some ((state.slot j),8))] m56 at h55
  have h56 := op56 b l56
  let m57 := writeAdvanced base 56 m56 .x6 (56#64)
  have l57 : Live p s base m57 57 := l56.written .x6 _ rfl rfl
  change Prefix p base stop state m56 [event base 56] m57 at h56
  have r57_21 : m57.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m57,m56,m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r57_6 : m57.regs.get? .x6 = some (56#64) := by
    simp (disch := decide) only [m57,m56,m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot57 : Slot state (state.events+word q.cursor) := (by simpa [word] using recordSlot b valid extent space 0 (by decide) (by decide))
  have h57 := store_prefix b slot57 57 l57 (word := 56#64) (ptr := (state.events+word q.cursor))
    (.Regidx 6) (.Regidx 21) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg21 u _ (prep_read r57_21 regs (by decide)))
    (fun u regs => reg6 u _ (prep_read r57_6 regs (by decide)))
  rw [observe57 _ _ _ r57_21] at h57
  let m58 := stored 57 base (p.physical (state.events+word q.cursor)) (56#64) m57
  have l58 : Live p s base m58 58 := l57.stored_next b slot57 _ rfl
  have mem57 := stored_memory (p:=p) (t:=m57) 57 base (state.events+word q.cursor) (56#64) mem55
  change Prefix p base stop state m57 [event base 57 (some ((state.events+word q.cursor),8))] m58 at h57
  have h58 := op58 b l58
  let m59 := writeAdvanced base 58 m58 .x7 (1#64)
  have l59 : Live p s base m59 59 := l58.written .x7 _ rfl rfl
  change Prefix p base stop state m58 [event base 58] m59 at h58
  have r59_21 : m59.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r59_7 : m59.regs.get? .x7 = some (1#64) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot59 : Slot state ((state.events+word q.cursor)+8#64) := (recordSlot b valid extent space 8 (by decide) (by decide))
  have h59 := store_prefix b slot59 59 l59 (word := 1#64) (ptr := (state.events+word q.cursor))
    (.Regidx 7) (.Regidx 21) 8 rfl rfl
    (fun u regs => reg21 u _ (prep_read r59_21 regs (by decide)))
    (fun u regs => reg7 u _ (prep_read r59_7 regs (by decide)))
  rw [observe59 _ _ _ r59_21] at h59
  let m60 := stored 59 base (p.physical ((state.events+word q.cursor)+8#64)) (1#64) m59
  have l60 : Live p s base m60 60 := l59.stored_next b slot59 _ rfl
  have mem59 := stored_memory (p:=p) (t:=m59) 59 base ((state.events+word q.cursor)+8#64) (1#64) mem57
  have r60_21 : m60.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m60,m59,m58,m57,m56,m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r60_22 : m60.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m60,m59,m58,m57,m56,m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot60 : Slot state ((state.events+word q.cursor)+16#64) := (recordSlot b valid extent space 16 (by decide) (by decide))
  have h60 := store_prefix b slot60 60 l60 (word := fd) (ptr := (state.events+word q.cursor))
    (.Regidx 22) (.Regidx 21) 16 rfl rfl
    (fun u regs => reg21 u _ (prep_read r60_21 regs (by decide)))
    (fun u regs => reg22 u _ (prep_read r60_22 regs (by decide)))
  rw [observe60 _ _ _ r60_21] at h60
  let m61 := stored 60 base (p.physical ((state.events+word q.cursor)+16#64)) (fd) m60
  have l61 : Live p s base m61 61 := l60.stored_next b slot60 _ rfl
  have mem60 := stored_memory (p:=p) (t:=m60) 60 base ((state.events+word q.cursor)+16#64) (fd) mem59
  have r61_2 : m61.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r61_9 : m61.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r61_18 : m61.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r61_19 : m61.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r61_6 : m61.regs.get? .x6 = some (56#64) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  exact ⟨m61,h55.append (h56.append (h57.append (h58.append (h59.append (h60))))),l61,r61_2,r61_9,r61_18,r61_19,r61_6,mem60⟩

end Libp2p.ShellAcceptPending.RISCV64
