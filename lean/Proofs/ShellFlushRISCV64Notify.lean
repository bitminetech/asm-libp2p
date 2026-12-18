import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doNotify (b : Boundary p s base state stop) (live : Live p s base t 51)
    {sent remaining error : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in20 : t.regs.get? .x20 = some (remaining))
    (in19 : t.regs.get? .x19 = some (sent))
    (in21 : t.regs.get? .x21 = some (error))
    (val53 : mappedBytes (p.view t) (state.ctx+8#64) 8 = state.request.handle)
    : ∃ u, Prefix p base stop state t ([event base 51,event base 52,event base 53 (some ((state.ctx+8#64),8)),event base 54,event base 55 (some ((state.frame+112#64),8)),event base 56 (some ((state.frame+120#64),8)),event base 57 (some ((state.frame+128#64),8)),event base 58]) u ∧
      Live p s base u 59 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x20 = some (remaining) ∧
      u.regs.get? .x19 = some (sent) ∧
      u.regs.get? .x21 = some (error) ∧
      u.regs.get? .x10 = some (state.events) ∧
      u.regs.get? .x11 = some ((state.frame + 112#64)) ∧
      u.mem = (store p (store p (store p t (state.frame+112#64) (5#64)) (state.frame+120#64) (state.request.handle)) (state.frame+128#64) (sent)).mem := by
  let m51 := t
  have l51 : Live p s base m51 51 := live
  have r51_18 : m51.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h51 := op51 b l51 r51_18
  rw [BitVec.add_zero] at h51
  let m52 := writeAdvanced base 51 m51 .x10 (state.events)
  have l52 : Live p s base m52 52 := l51.written .x10 _ rfl rfl
  change Prefix p base stop state m51 [event base 51] m52 at h51
  have h52 := op52 b l52
  let m53 := writeAdvanced base 52 m52 .x11 (5#64)
  have l53 : Live p s base m53 53 := l52.written .x11 _ rfl rfl
  change Prefix p base stop state m52 [event base 52] m53 at h52
  have r53_9 : m53.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h53 := field_prefix b l53.stable l53.image 53 l53.pc
    (ptr := state.ctx) (address := (state.ctx+8#64)) (.Regidx 12) (.Regidx 9) 8 rfl rfl
    (loan := (.wordAt (entrySlot b 8 (by decide) (by decide)))) (entrySlot b 8 (by decide) (by decide)).aligned
    (fun u regs => reg9 u _ (prep_read r53_9 regs (by decide))) .x12 rfl (by decide) put12
  have v53 : mappedBytes (p.view m53) (state.ctx+8#64) 8 = state.request.handle := val53
  rw [v53, observe53 _ _ _ r53_9] at h53
  let m54 := writeAdvanced base 53 m53 .x12 (state.request.handle)
  have l54 : Live p s base m54 54 := l53.written .x12 _ rfl rfl
  change Prefix p base stop state m53 [event base 53 (some ((state.ctx+8#64),8))] m54 at h53
  have r54_19 : m54.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h54 := op54 b l54 r54_19
  rw [BitVec.add_zero] at h54
  let m55 := writeAdvanced base 54 m54 .x13 (sent)
  have l55 : Live p s base m55 55 := l54.written .x13 _ rfl rfl
  change Prefix p base stop state m54 [event base 54] m55 at h54
  have r55_2 : m55.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r55_11 : m55.regs.get? .x11 = some (5#64) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have slot55 : Slot state (state.frame+112#64) := (scratch b 112 (by decide) (by decide))
  have h55 := store_prefix b slot55 55 l55 (word := 5#64) (ptr := state.frame)
    (.Regidx 11) (.Regidx 2) 112 rfl rfl
    (fun u regs => reg2 u _ (prep_read r55_2 regs (by decide)))
    (fun u regs => reg11 u _ (prep_read r55_11 regs (by decide)))
  rw [observe55 _ _ _ r55_2] at h55
  let m56 := stored 55 base (p.physical (state.frame+112#64)) (5#64) m55
  have l56 : Live p s base m56 56 := l55.stored_next b slot55 _ rfl
  have mem55 := stored_memory (p:=p) (t:=m55) 55 base (state.frame+112#64) (5#64) (show m55.mem = t.mem from rfl)
  have r56_2 : m56.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r56_12 : m56.regs.get? .x12 = some (state.request.handle) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have slot56 : Slot state (state.frame+120#64) := (scratch b 120 (by decide) (by decide))
  have h56 := store_prefix b slot56 56 l56 (word := state.request.handle) (ptr := state.frame)
    (.Regidx 12) (.Regidx 2) 120 rfl rfl
    (fun u regs => reg2 u _ (prep_read r56_2 regs (by decide)))
    (fun u regs => reg12 u _ (prep_read r56_12 regs (by decide)))
  rw [observe56 _ _ _ r56_2] at h56
  let m57 := stored 56 base (p.physical (state.frame+120#64)) (state.request.handle) m56
  have l57 : Live p s base m57 57 := l56.stored_next b slot56 _ rfl
  have mem56 := stored_memory (p:=p) (t:=m56) 56 base (state.frame+120#64) (state.request.handle) mem55
  have r57_2 : m57.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r57_13 : m57.regs.get? .x13 = some (sent) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have slot57 : Slot state (state.frame+128#64) := (scratch b 128 (by decide) (by decide))
  have h57 := store_prefix b slot57 57 l57 (word := sent) (ptr := state.frame)
    (.Regidx 13) (.Regidx 2) 128 rfl rfl
    (fun u regs => reg2 u _ (prep_read r57_2 regs (by decide)))
    (fun u regs => reg13 u _ (prep_read r57_13 regs (by decide)))
  rw [observe57 _ _ _ r57_2] at h57
  let m58 := stored 57 base (p.physical (state.frame+128#64)) (sent) m57
  have l58 : Live p s base m58 58 := l57.stored_next b slot57 _ rfl
  have mem57 := stored_memory (p:=p) (t:=m57) 57 base (state.frame+128#64) (sent) mem56
  have r58_2 : m58.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have h58 := op58 b l58 r58_2
  let m59 := writeAdvanced base 58 m58 .x11 ((state.frame + 112#64))
  have l59 : Live p s base m59 59 := l58.written .x11 _ rfl rfl
  change Prefix p base stop state m58 [event base 58] m59 at h58
  have r59_2 : m59.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r59_9 : m59.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r59_18 : m59.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r59_20 : m59.regs.get? .x20 = some (remaining) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r59_19 : m59.regs.get? .x19 = some (sent) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r59_21 : m59.regs.get? .x21 = some (error) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r59_10 : m59.regs.get? .x10 = some (state.events) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  have r59_11 : m59.regs.get? .x11 = some ((state.frame + 112#64)) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in20,in19,in21]
  exact ⟨m59,h51.append (h52.append (h53.append (h54.append (h55.append (h56.append (h57.append (h58))))))),l59,r59_2,r59_9,r59_18,r59_20,r59_19,r59_21,r59_10,r59_11,mem57⟩

end Libp2p.ShellFlush.RISCV64
