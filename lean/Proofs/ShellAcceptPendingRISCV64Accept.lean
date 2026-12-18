import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doAccept (b : Boundary p s base state stop) (live : Live p s base t 29)
    {q : Request} {j : Nat}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (state.request.listener))
    (in20 : t.regs.get? .x20 = some ((state.slot j)))
    (in21 : t.regs.get? .x21 = some ((state.events+word q.cursor)))
    : ∃ u, Prefix p base stop state t ([event base 29,event base 30 (some ((state.frame+192#64),8)),event base 31,event base 32,event base 33]) u ∧
      Live p s base u 34 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (state.request.listener) ∧
      u.regs.get? .x20 = some ((state.slot j)) ∧
      u.regs.get? .x21 = some ((state.events+word q.cursor)) ∧
      u.regs.get? .x10 = some (state.request.listener) ∧
      u.regs.get? .x11 = some ((state.frame + 64#64)) ∧
      u.regs.get? .x12 = some ((state.frame + 192#64)) ∧
      u.mem = (store p t (state.frame+192#64) (128#64)).mem := by
  let m29 := t
  have l29 : Live p s base m29 29 := live
  have h29 := op29 b l29
  let m30 := writeAdvanced base 29 m29 .x5 (128#64)
  have l30 : Live p s base m30 30 := l29.written .x5 _ rfl rfl
  change Prefix p base stop state m29 [event base 29] m30 at h29
  have r30_2 : m30.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have r30_5 : m30.regs.get? .x5 = some (128#64) := by
    simp (disch := decide) only [m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have slot30 : Slot state (state.frame+192#64) := (scratch b 192 (by decide) (by decide))
  have h30 := store_prefix b slot30 30 l30 (word := 128#64) (ptr := state.frame)
    (.Regidx 5) (.Regidx 2) 192 rfl rfl
    (fun u regs => reg2 u _ (prep_read r30_2 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r30_5 regs (by decide)))
  rw [observe30 _ _ _ r30_2] at h30
  let m31 := stored 30 base (p.physical (state.frame+192#64)) (128#64) m30
  have l31 : Live p s base m31 31 := l30.stored_next b slot30 _ rfl
  have mem30 := stored_memory (p:=p) (t:=m30) 30 base (state.frame+192#64) (128#64) (show m30.mem = t.mem from rfl)
  have r31_19 : m31.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have h31 := op31 b l31 r31_19
  rw [BitVec.add_zero] at h31
  let m32 := writeAdvanced base 31 m31 .x10 (state.request.listener)
  have l32 : Live p s base m32 32 := l31.written .x10 _ rfl rfl
  change Prefix p base stop state m31 [event base 31] m32 at h31
  have r32_2 : m32.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have h32 := op32 b l32 r32_2
  let m33 := writeAdvanced base 32 m32 .x11 ((state.frame + 64#64))
  have l33 : Live p s base m33 33 := l32.written .x11 _ rfl rfl
  change Prefix p base stop state m32 [event base 32] m33 at h32
  have r33_2 : m33.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have h33 := op33 b l33 r33_2
  let m34 := writeAdvanced base 33 m33 .x12 ((state.frame + 192#64))
  have l34 : Live p s base m34 34 := l33.written .x12 _ rfl rfl
  change Prefix p base stop state m33 [event base 33] m34 at h33
  have r34_2 : m34.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have r34_9 : m34.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have r34_18 : m34.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have r34_19 : m34.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have r34_20 : m34.regs.get? .x20 = some ((state.slot j)) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have r34_21 : m34.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have r34_10 : m34.regs.get? .x10 = some (state.request.listener) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have r34_11 : m34.regs.get? .x11 = some ((state.frame + 64#64)) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  have r34_12 : m34.regs.get? .x12 = some ((state.frame + 192#64)) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21]
  exact ⟨m34,h29.append (h30.append (h31.append (h32.append (h33)))),l34,r34_2,r34_9,r34_18,r34_19,r34_20,r34_21,r34_10,r34_11,r34_12,mem30⟩

end Libp2p.ShellAcceptPending.RISCV64
