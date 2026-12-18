import Proofs.ShellUdpReadRISCV64Memory
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doRecord (b : Boundary p s base state stop) (live : Live p s base t 45)
    {q : Request} {n : Nat} (valid : Valid q) (extent : q.extent = state.request.extent)
    (space : 2112 ≤ q.room)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (word state.request.index))
    (in20 : t.regs.get? .x20 = some (state.request.socket))
    (in21 : t.regs.get? .x21 = some ((state.events+word q.cursor)))
    (in22 : t.regs.get? .x22 = some (word n))
    : ∃ u, Prefix p base stop state t ([event base 45,event base 46,event base 47 (some ((state.events+word q.cursor),8)),event base 48,event base 49 (some (((state.events+word q.cursor)+8#64),8)),event base 50 (some (((state.events+word q.cursor)+16#64),8)),event base 51 (some (((state.events+word q.cursor)+56#64),8))]) u ∧
      Live p s base u 52 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (word state.request.index) ∧
      u.regs.get? .x20 = some (state.request.socket) ∧
      u.regs.get? .x6 = some (((word n + 71#64) &&& 0xfffffffffffffff8#64)) ∧
      u.mem = (store p (store p (store p (store p t (state.events+word q.cursor) (((word n + 71#64) &&& 0xfffffffffffffff8#64))) ((state.events+word q.cursor)+8#64) (24#64)) ((state.events+word q.cursor)+16#64) (word state.request.index)) ((state.events+word q.cursor)+56#64) (word n)).mem := by
  let m45 := t
  have l45 : Live p s base m45 45 := live
  have r45_22 : m45.regs.get? .x22 = some (word n) := by
    simp (disch := decide) only [m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have h45 := op45 b l45 r45_22
  let m46 := writeAdvanced base 45 m45 .x6 ((word n + 71#64))
  have l46 : Live p s base m46 46 := l45.written .x6 _ rfl rfl
  change Prefix p base stop state m45 [event base 45] m46 at h45
  have r46_6 : m46.regs.get? .x6 = some ((word n + 71#64)) := by
    simp (disch := decide) only [m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have h46 := op46 b l46 r46_6
  let m47 := writeAdvanced base 46 m46 .x6 (((word n + 71#64) &&& 0xfffffffffffffff8#64))
  have l47 : Live p s base m47 47 := l46.written .x6 _ rfl rfl
  change Prefix p base stop state m46 [event base 46] m47 at h46
  have r47_21 : m47.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r47_6 : m47.regs.get? .x6 = some (((word n + 71#64) &&& 0xfffffffffffffff8#64)) := by
    simp (disch := decide) only [m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot47 : Slot state (state.events+word q.cursor) := (by simpa [word] using recordSlot b valid extent space 0 (by decide) (by decide))
  have h47 := store_prefix b slot47 47 l47 (word := ((word n + 71#64) &&& 0xfffffffffffffff8#64)) (ptr := (state.events+word q.cursor))
    (.Regidx 6) (.Regidx 21) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg21 u _ (prep_read r47_21 regs (by decide)))
    (fun u regs => reg6 u _ (prep_read r47_6 regs (by decide)))
  rw [observe47 _ _ _ r47_21] at h47
  let m48 := stored 47 base (p.physical (state.events+word q.cursor)) (((word n + 71#64) &&& 0xfffffffffffffff8#64)) m47
  have l48 : Live p s base m48 48 := l47.stored_next b slot47 _ rfl
  have mem47 := stored_memory (p:=p) (t:=m47) 47 base (state.events+word q.cursor) (((word n + 71#64) &&& 0xfffffffffffffff8#64)) (show m47.mem = t.mem from rfl)
  change Prefix p base stop state m47 [event base 47 (some ((state.events+word q.cursor),8))] m48 at h47
  have h48 := op48 b l48
  let m49 := writeAdvanced base 48 m48 .x7 (24#64)
  have l49 : Live p s base m49 49 := l48.written .x7 _ rfl rfl
  change Prefix p base stop state m48 [event base 48] m49 at h48
  have r49_21 : m49.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r49_7 : m49.regs.get? .x7 = some (24#64) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot49 : Slot state ((state.events+word q.cursor)+8#64) := (recordSlot b valid extent space 8 (by decide) (by decide))
  have h49 := store_prefix b slot49 49 l49 (word := 24#64) (ptr := (state.events+word q.cursor))
    (.Regidx 7) (.Regidx 21) 8 rfl rfl
    (fun u regs => reg21 u _ (prep_read r49_21 regs (by decide)))
    (fun u regs => reg7 u _ (prep_read r49_7 regs (by decide)))
  rw [observe49 _ _ _ r49_21] at h49
  let m50 := stored 49 base (p.physical ((state.events+word q.cursor)+8#64)) (24#64) m49
  have l50 : Live p s base m50 50 := l49.stored_next b slot49 _ rfl
  have mem49 := stored_memory (p:=p) (t:=m49) 49 base ((state.events+word q.cursor)+8#64) (24#64) mem47
  have r50_21 : m50.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r50_19 : m50.regs.get? .x19 = some (word state.request.index) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot50 : Slot state ((state.events+word q.cursor)+16#64) := (recordSlot b valid extent space 16 (by decide) (by decide))
  have h50 := store_prefix b slot50 50 l50 (word := word state.request.index) (ptr := (state.events+word q.cursor))
    (.Regidx 19) (.Regidx 21) 16 rfl rfl
    (fun u regs => reg21 u _ (prep_read r50_21 regs (by decide)))
    (fun u regs => reg19 u _ (prep_read r50_19 regs (by decide)))
  rw [observe50 _ _ _ r50_21] at h50
  let m51 := stored 50 base (p.physical ((state.events+word q.cursor)+16#64)) (word state.request.index) m50
  have l51 : Live p s base m51 51 := l50.stored_next b slot50 _ rfl
  have mem50 := stored_memory (p:=p) (t:=m50) 50 base ((state.events+word q.cursor)+16#64) (word state.request.index) mem49
  have r51_21 : m51.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r51_22 : m51.regs.get? .x22 = some (word n) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have slot51 : Slot state ((state.events+word q.cursor)+56#64) := (recordSlot b valid extent space 56 (by decide) (by decide))
  have h51 := store_prefix b slot51 51 l51 (word := word n) (ptr := (state.events+word q.cursor))
    (.Regidx 22) (.Regidx 21) 56 rfl rfl
    (fun u regs => reg21 u _ (prep_read r51_21 regs (by decide)))
    (fun u regs => reg22 u _ (prep_read r51_22 regs (by decide)))
  rw [observe51 _ _ _ r51_21] at h51
  let m52 := stored 51 base (p.physical ((state.events+word q.cursor)+56#64)) (word n) m51
  have l52 : Live p s base m52 52 := l51.stored_next b slot51 _ rfl
  have mem51 := stored_memory (p:=p) (t:=m51) 51 base ((state.events+word q.cursor)+56#64) (word n) mem50
  have r52_2 : m52.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r52_9 : m52.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r52_18 : m52.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r52_19 : m52.regs.get? .x19 = some (word state.request.index) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r52_20 : m52.regs.get? .x20 = some (state.request.socket) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r52_6 : m52.regs.get? .x6 = some (((word n + 71#64) &&& 0xfffffffffffffff8#64)) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  exact ⟨m52,h45.append (h46.append (h47.append (h48.append (h49.append (h50.append (h51)))))),l52,r52_2,r52_9,r52_18,r52_19,r52_20,r52_6,mem51⟩

end Libp2p.ShellUdpRead.RISCV64
