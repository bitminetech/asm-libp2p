import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doInstall (b : Boundary p s base state stop) (live : Live p s base t 85)
    {fd : Address} (hj : state.request.count < 4)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    (val85 : mappedBytes (p.view t) (state.ctx+96#64) 8 = word state.request.count)
    : ∃ u, Prefix p base stop state t ([event base 85 (some ((state.ctx+96#64),8)),event base 86 (some ((state.result+8#64),8)),event base 87,event base 88,event base 89,event base 90 (some ((state.slot state.request.count),8)),event base 91,event base 92 (some ((state.ctx+96#64),8)),event base 93]) u ∧
      Live p s base u 101 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.mem = (store p (store p (store p t (state.result+8#64) (word state.request.count)) (state.slot state.request.count) (fd)) (state.ctx+96#64) ((word state.request.count + 1#64))).mem := by
  let m85 := t
  have l85 : Live p s base m85 85 := live
  have r85_9 : m85.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have h85 := field_prefix b l85.stable l85.image 85 l85.pc
    (ptr := state.ctx) (address := (state.ctx+96#64)) (.Regidx 5) (.Regidx 9) 96 rfl rfl
    (loan := (.wordAt (entrySlot b 96 (by decide) (by decide)))) (entrySlot b 96 (by decide) (by decide)).aligned
    (fun u regs => reg9 u _ (prep_read r85_9 regs (by decide))) .x5 rfl (by decide) put5
  have v85 : mappedBytes (p.view m85) (state.ctx+96#64) 8 = word state.request.count := val85
  rw [v85, observe85 _ _ _ r85_9] at h85
  let m86 := writeAdvanced base 85 m85 .x5 (word state.request.count)
  have l86 : Live p s base m86 86 := l85.written .x5 _ rfl rfl
  change Prefix p base stop state m85 [event base 85 (some ((state.ctx+96#64),8))] m86 at h85
  have r86_19 : m86.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have r86_5 : m86.regs.get? .x5 = some (word state.request.count) := by
    simp (disch := decide) only [m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have slot86 : Slot state (state.result+8#64) := (resultSlot b 8 (by decide) (by decide))
  have h86 := store_prefix b slot86 86 l86 (word := word state.request.count) (ptr := state.result)
    (.Regidx 5) (.Regidx 19) 8 rfl rfl
    (fun u regs => reg19 u _ (prep_read r86_19 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r86_5 regs (by decide)))
  rw [observe86 _ _ _ r86_19] at h86
  let m87 := stored 86 base (p.physical (state.result+8#64)) (word state.request.count) m86
  have l87 : Live p s base m87 87 := l86.stored_next b slot86 _ rfl
  have mem86 := stored_memory (p:=p) (t:=m86) 86 base (state.result+8#64) (word state.request.count) (show m86.mem = t.mem from rfl)
  have r87_9 : m87.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m87,m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have h87 := op87 b l87 r87_9
  let m88 := writeAdvanced base 87 m87 .x6 ((state.ctx + 104#64))
  have l88 : Live p s base m88 88 := l87.written .x6 _ rfl rfl
  change Prefix p base stop state m87 [event base 87] m88 at h87
  have r88_5 : m88.regs.get? .x5 = some (word state.request.count) := by
    simp (disch := decide) only [m88,m87,m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have h88 := op88 b l88 r88_5
  let m89 := writeAdvanced base 88 m88 .x7 ((word state.request.count <<< (3 : Nat)))
  have l89 : Live p s base m89 89 := l88.written .x7 _ rfl rfl
  change Prefix p base stop state m88 [event base 88] m89 at h88
  have r89_6 : m89.regs.get? .x6 = some ((state.ctx + 104#64)) := by
    simp (disch := decide) only [m89,m88,m87,m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have r89_7 : m89.regs.get? .x7 = some ((word state.request.count <<< (3 : Nat))) := by
    simp (disch := decide) only [m89,m88,m87,m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have h89 := op89 b l89 r89_6 r89_7
  have idx : state.ctx + 104#64 + (word state.request.count <<< (3 : Nat)) = state.slot state.request.count := by
    have finite : state.request.count = 0 ∨ state.request.count = 1 ∨ state.request.count = 2 ∨ state.request.count = 3 := by omega
    rcases finite with h|h|h|h <;> rw [h] <;> rfl
  rw [idx] at h89
  let m90 := writeAdvanced base 89 m89 .x6 ((state.slot state.request.count))
  have l90 : Live p s base m90 90 := l89.written .x6 _ rfl rfl
  change Prefix p base stop state m89 [event base 89] m90 at h89
  have r90_6 : m90.regs.get? .x6 = some ((state.slot state.request.count)) := by
    simp (disch := decide) only [m90,m89,m88,m87,m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have r90_22 : m90.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m90,m89,m88,m87,m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have slot90 : Slot state (state.slot state.request.count) := (pendingSlot b hj)
  have h90 := store_prefix b slot90 90 l90 (word := fd) (ptr := (state.slot state.request.count))
    (.Regidx 22) (.Regidx 6) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg6 u _ (prep_read r90_6 regs (by decide)))
    (fun u regs => reg22 u _ (prep_read r90_22 regs (by decide)))
  rw [observe90 _ _ _ r90_6] at h90
  let m91 := stored 90 base (p.physical (state.slot state.request.count)) (fd) m90
  have l91 : Live p s base m91 91 := l90.stored_next b slot90 _ rfl
  have mem90 := stored_memory (p:=p) (t:=m90) 90 base (state.slot state.request.count) (fd) mem86
  change Prefix p base stop state m90 [event base 90 (some ((state.slot state.request.count),8))] m91 at h90
  have r91_5 : m91.regs.get? .x5 = some (word state.request.count) := by
    simp (disch := decide) only [m91,m90,m89,m88,m87,m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have h91 := op91 b l91 r91_5
  let m92 := writeAdvanced base 91 m91 .x5 ((word state.request.count + 1#64))
  have l92 : Live p s base m92 92 := l91.written .x5 _ rfl rfl
  change Prefix p base stop state m91 [event base 91] m92 at h91
  have r92_9 : m92.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m92,m91,m90,m89,m88,m87,m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have r92_5 : m92.regs.get? .x5 = some ((word state.request.count + 1#64)) := by
    simp (disch := decide) only [m92,m91,m90,m89,m88,m87,m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  have slot92 : Slot state (state.ctx+96#64) := (entrySlot b 96 (by decide) (by decide))
  have h92 := store_prefix b slot92 92 l92 (word := (word state.request.count + 1#64)) (ptr := state.ctx)
    (.Regidx 5) (.Regidx 9) 96 rfl rfl
    (fun u regs => reg9 u _ (prep_read r92_9 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r92_5 regs (by decide)))
  rw [observe92 _ _ _ r92_9] at h92
  let m93 := stored 92 base (p.physical (state.ctx+96#64)) ((word state.request.count + 1#64)) m92
  have l93 : Live p s base m93 93 := l92.stored_next b slot92 _ rfl
  have mem92 := stored_memory (p:=p) (t:=m92) 92 base (state.ctx+96#64) ((word state.request.count + 1#64)) mem90
  have h93 := branch93 b l93
  let m94 := jumpAdvanced base 93 m93 (sitePC base 101)
  have l94 : Live p s base m94 101 := l93.jumped
  have r94_2 : m94.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m94,m93,m92,m91,m90,m89,m88,m87,m86,m85,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in19,in22]
  exact ⟨m94,h85.append (h86.append (h87.append (h88.append (h89.append (h90.append (h91.append (h92.append (h93)))))))),l94,r94_2,mem92⟩

end Libp2p.ShellBind.RISCV64
