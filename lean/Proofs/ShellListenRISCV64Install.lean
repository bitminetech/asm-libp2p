import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doInstall (b : Boundary p s base state stop) (live : Live p s base t 80)
    {fd : Address} (hj : state.request.count < 4)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in22 : t.regs.get? .x22 = some (fd))
    (val80 : mappedBytes (p.view t) (state.ctx+32#64) 8 = word state.request.count)
    : ∃ u, Prefix p base stop state t ([event base 80 (some ((state.ctx+32#64),8)),event base 81,event base 82,event base 83,event base 84 (some ((state.slot state.request.count),8)),event base 85,event base 86 (some ((state.ctx+32#64),8)),event base 87]) u ∧
      Live p s base u 95 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.mem = (store p (store p t (state.slot state.request.count) (fd)) (state.ctx+32#64) ((word state.request.count + 1#64))).mem := by
  let m80 := t
  have l80 : Live p s base m80 80 := live
  have r80_9 : m80.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m80,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in22]
  have h80 := field_prefix b l80.stable l80.image 80 l80.pc
    (ptr := state.ctx) (address := (state.ctx+32#64)) (.Regidx 5) (.Regidx 9) 32 rfl rfl
    (loan := (.wordAt (entrySlot b 32 (by decide) (by decide)))) (entrySlot b 32 (by decide) (by decide)).aligned
    (fun u regs => reg9 u _ (prep_read r80_9 regs (by decide))) .x5 rfl (by decide) put5
  have v80 : mappedBytes (p.view m80) (state.ctx+32#64) 8 = word state.request.count := val80
  rw [v80, observe80 _ _ _ r80_9] at h80
  let m81 := writeAdvanced base 80 m80 .x5 (word state.request.count)
  have l81 : Live p s base m81 81 := l80.written .x5 _ rfl rfl
  change Prefix p base stop state m80 [event base 80 (some ((state.ctx+32#64),8))] m81 at h80
  have r81_9 : m81.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m81,m80,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in22]
  have h81 := op81 b l81 r81_9
  let m82 := writeAdvanced base 81 m81 .x6 ((state.ctx + 40#64))
  have l82 : Live p s base m82 82 := l81.written .x6 _ rfl rfl
  change Prefix p base stop state m81 [event base 81] m82 at h81
  have r82_5 : m82.regs.get? .x5 = some (word state.request.count) := by
    simp (disch := decide) only [m82,m81,m80,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in22]
  have h82 := op82 b l82 r82_5
  let m83 := writeAdvanced base 82 m82 .x7 ((word state.request.count <<< (3 : Nat)))
  have l83 : Live p s base m83 83 := l82.written .x7 _ rfl rfl
  change Prefix p base stop state m82 [event base 82] m83 at h82
  have r83_6 : m83.regs.get? .x6 = some ((state.ctx + 40#64)) := by
    simp (disch := decide) only [m83,m82,m81,m80,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in22]
  have r83_7 : m83.regs.get? .x7 = some ((word state.request.count <<< (3 : Nat))) := by
    simp (disch := decide) only [m83,m82,m81,m80,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in22]
  have h83 := op83 b l83 r83_6 r83_7
  have idx : state.ctx + 40#64 + (word state.request.count <<< (3 : Nat)) = state.slot state.request.count := by
    have finite : state.request.count = 0 ∨ state.request.count = 1 ∨ state.request.count = 2 ∨ state.request.count = 3 := by omega
    rcases finite with h|h|h|h <;> rw [h] <;> rfl
  rw [idx] at h83
  let m84 := writeAdvanced base 83 m83 .x6 ((state.slot state.request.count))
  have l84 : Live p s base m84 84 := l83.written .x6 _ rfl rfl
  change Prefix p base stop state m83 [event base 83] m84 at h83
  have r84_6 : m84.regs.get? .x6 = some ((state.slot state.request.count)) := by
    simp (disch := decide) only [m84,m83,m82,m81,m80,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in22]
  have r84_22 : m84.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m84,m83,m82,m81,m80,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in22]
  have slot84 : Slot state (state.slot state.request.count) := (pendingSlot b hj)
  have h84 := store_prefix b slot84 84 l84 (word := fd) (ptr := (state.slot state.request.count))
    (.Regidx 22) (.Regidx 6) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg6 u _ (prep_read r84_6 regs (by decide)))
    (fun u regs => reg22 u _ (prep_read r84_22 regs (by decide)))
  rw [observe84 _ _ _ r84_6] at h84
  let m85 := stored 84 base (p.physical (state.slot state.request.count)) (fd) m84
  have l85 : Live p s base m85 85 := l84.stored_next b slot84 _ rfl
  have mem84 := stored_memory (p:=p) (t:=m84) 84 base (state.slot state.request.count) (fd) (show m84.mem = t.mem from rfl)
  change Prefix p base stop state m84 [event base 84 (some ((state.slot state.request.count),8))] m85 at h84
  have r85_5 : m85.regs.get? .x5 = some (word state.request.count) := by
    simp (disch := decide) only [m85,m84,m83,m82,m81,m80,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in22]
  have h85 := op85 b l85 r85_5
  let m86 := writeAdvanced base 85 m85 .x5 ((word state.request.count + 1#64))
  have l86 : Live p s base m86 86 := l85.written .x5 _ rfl rfl
  change Prefix p base stop state m85 [event base 85] m86 at h85
  have r86_9 : m86.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m86,m85,m84,m83,m82,m81,m80,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in22]
  have r86_5 : m86.regs.get? .x5 = some ((word state.request.count + 1#64)) := by
    simp (disch := decide) only [m86,m85,m84,m83,m82,m81,m80,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in22]
  have slot86 : Slot state (state.ctx+32#64) := (entrySlot b 32 (by decide) (by decide))
  have h86 := store_prefix b slot86 86 l86 (word := (word state.request.count + 1#64)) (ptr := state.ctx)
    (.Regidx 5) (.Regidx 9) 32 rfl rfl
    (fun u regs => reg9 u _ (prep_read r86_9 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r86_5 regs (by decide)))
  rw [observe86 _ _ _ r86_9] at h86
  let m87 := stored 86 base (p.physical (state.ctx+32#64)) ((word state.request.count + 1#64)) m86
  have l87 : Live p s base m87 87 := l86.stored_next b slot86 _ rfl
  have mem86 := stored_memory (p:=p) (t:=m86) 86 base (state.ctx+32#64) ((word state.request.count + 1#64)) mem84
  have h87 := branch87 b l87
  let m88 := jumpAdvanced base 87 m87 (sitePC base 95)
  have l88 : Live p s base m88 95 := l87.jumped
  have r88_2 : m88.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m88,m87,m86,m85,m84,m83,m82,m81,m80,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in22]
  exact ⟨m88,h80.append (h81.append (h82.append (h83.append (h84.append (h85.append (h86.append (h87))))))),l88,r88_2,mem86⟩

end Libp2p.ShellListen.RISCV64
