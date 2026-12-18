import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doTest (b : Boundary p s base state stop) (live : Live p s base t 22)
    {q : Request} {j n : Nat} (hj : j < 16)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (state.request.listener))
    (in20 : t.regs.get? .x20 = some ((state.slot j)))
    (in21 : t.regs.get? .x21 = some ((state.events+word q.cursor)))
    (in22 : t.regs.get? .x22 = some (word n))
    (val22 : mappedBytes (p.view t) (state.slot j) 8 = q.slots j)
    : ∃ u, Prefix p base stop state t ([event base 22 (some ((state.slot j),8)),event base 23]) u ∧
      Live p s base u 24 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (state.request.listener) ∧
      u.regs.get? .x20 = some ((state.slot j)) ∧
      u.regs.get? .x21 = some ((state.events+word q.cursor)) ∧
      u.regs.get? .x22 = some (word n) ∧
      u.regs.get? .x5 = some (q.slots j) ∧
      u.regs.get? .x6 = some (18446744073709551615#64) ∧
      u.mem = t.mem := by
  let m22 := t
  have l22 : Live p s base m22 22 := live
  have r22_20 : m22.regs.get? .x20 = some ((state.slot j)) := by
    simp (disch := decide) only [m22,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have h22 := field_prefix b l22.stable l22.image 22 l22.pc
    (ptr := (state.slot j)) (address := (state.slot j)) (.Regidx 5) (.Regidx 20) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (pendingSlot b hj))) (pendingSlot b hj).aligned
    (fun u regs => reg20 u _ (prep_read r22_20 regs (by decide))) .x5 rfl (by decide) put5
  have v22 : mappedBytes (p.view m22) (state.slot j) 8 = q.slots j := val22
  rw [v22, observe22 _ _ _ r22_20] at h22
  let m23 := writeAdvanced base 22 m22 .x5 (q.slots j)
  have l23 : Live p s base m23 23 := l22.written .x5 _ rfl rfl
  change Prefix p base stop state m22 [event base 22 (some ((state.slot j),8))] m23 at h22
  have h23 := op23 b l23
  let m24 := writeAdvanced base 23 m23 .x6 (18446744073709551615#64)
  have l24 : Live p s base m24 24 := l23.written .x6 _ rfl rfl
  change Prefix p base stop state m23 [event base 23] m24 at h23
  have r24_2 : m24.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m24,m23,m22,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r24_9 : m24.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m24,m23,m22,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r24_18 : m24.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m24,m23,m22,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r24_19 : m24.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m24,m23,m22,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r24_20 : m24.regs.get? .x20 = some ((state.slot j)) := by
    simp (disch := decide) only [m24,m23,m22,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r24_21 : m24.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m24,m23,m22,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r24_22 : m24.regs.get? .x22 = some (word n) := by
    simp (disch := decide) only [m24,m23,m22,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r24_5 : m24.regs.get? .x5 = some (q.slots j) := by
    simp (disch := decide) only [m24,m23,m22,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r24_6 : m24.regs.get? .x6 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m24,m23,m22,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  exact ⟨m24,h22.append (h23),l24,r24_2,r24_9,r24_18,r24_19,r24_20,r24_21,r24_22,r24_5,r24_6,rfl⟩

end Libp2p.ShellAcceptPending.RISCV64
