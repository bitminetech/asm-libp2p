import Proofs.ShellUdpReadRISCV64Memory
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doReceive (b : Boundary p s base state stop) (live : Live p s base t 23)
    {q : Request}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (word state.request.index))
    (in20 : t.regs.get? .x20 = some (state.request.socket))
    (in6 : t.regs.get? .x6 = some (word q.offset))
    (in7 : t.regs.get? .x7 = some (word q.count))
    : ∃ u, Prefix p base stop state t ([event base 23,event base 24,event base 25,event base 26 (some ((state.frame+192#64),8)),event base 27,event base 28,event base 29,event base 30,event base 31,event base 32,event base 33,event base 34]) u ∧
      Live p s base u 35 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (word state.request.index) ∧
      u.regs.get? .x20 = some (state.request.socket) ∧
      u.regs.get? .x21 = some (((state.events + word q.offset) + word q.count)) ∧
      u.regs.get? .x10 = some (state.request.socket) ∧
      u.regs.get? .x11 = some ((((state.events + word q.offset) + word q.count) + 64#64)) ∧
      u.regs.get? .x12 = some ((1#64 <<< (11 : Nat))) ∧
      u.regs.get? .x13 = some (64#64) ∧
      u.regs.get? .x14 = some ((state.frame + 64#64)) ∧
      u.regs.get? .x15 = some ((state.frame + 192#64)) ∧
      u.regs.get? .x17 = some (207#64) ∧
      u.mem = (store p t (state.frame+192#64) (128#64)).mem := by
  let m23 := t
  have l23 : Live p s base m23 23 := live
  have r23_18 : m23.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r23_6 : m23.regs.get? .x6 = some (word q.offset) := by
    simp (disch := decide) only [m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have h23 := op23 b l23 r23_18 r23_6
  let m24 := writeAdvanced base 23 m23 .x21 ((state.events + word q.offset))
  have l24 : Live p s base m24 24 := l23.written .x21 _ rfl rfl
  change Prefix p base stop state m23 [event base 23] m24 at h23
  have r24_21 : m24.regs.get? .x21 = some ((state.events + word q.offset)) := by
    simp (disch := decide) only [m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r24_7 : m24.regs.get? .x7 = some (word q.count) := by
    simp (disch := decide) only [m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have h24 := op24 b l24 r24_21 r24_7
  let m25 := writeAdvanced base 24 m24 .x21 (((state.events + word q.offset) + word q.count))
  have l25 : Live p s base m25 25 := l24.written .x21 _ rfl rfl
  change Prefix p base stop state m24 [event base 24] m25 at h24
  have h25 := op25 b l25
  let m26 := writeAdvanced base 25 m25 .x5 (128#64)
  have l26 : Live p s base m26 26 := l25.written .x5 _ rfl rfl
  change Prefix p base stop state m25 [event base 25] m26 at h25
  have r26_2 : m26.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r26_5 : m26.regs.get? .x5 = some (128#64) := by
    simp (disch := decide) only [m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have slot26 : Slot state (state.frame+192#64) := (scratch b 192 (by decide) (by decide))
  have h26 := store_prefix b slot26 26 l26 (word := 128#64) (ptr := state.frame)
    (.Regidx 5) (.Regidx 2) 192 rfl rfl
    (fun u regs => reg2 u _ (prep_read r26_2 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r26_5 regs (by decide)))
  rw [observe26 _ _ _ r26_2] at h26
  let m27 := stored 26 base (p.physical (state.frame+192#64)) (128#64) m26
  have l27 : Live p s base m27 27 := l26.stored_next b slot26 _ rfl
  have mem26 := stored_memory (p:=p) (t:=m26) 26 base (state.frame+192#64) (128#64) (show m26.mem = t.mem from rfl)
  have r27_20 : m27.regs.get? .x20 = some (state.request.socket) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have h27 := op27 b l27 r27_20
  rw [BitVec.add_zero] at h27
  let m28 := writeAdvanced base 27 m27 .x10 (state.request.socket)
  have l28 : Live p s base m28 28 := l27.written .x10 _ rfl rfl
  change Prefix p base stop state m27 [event base 27] m28 at h27
  have r28_21 : m28.regs.get? .x21 = some (((state.events + word q.offset) + word q.count)) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have h28 := op28 b l28 r28_21
  let m29 := writeAdvanced base 28 m28 .x11 ((((state.events + word q.offset) + word q.count) + 64#64))
  have l29 : Live p s base m29 29 := l28.written .x11 _ rfl rfl
  change Prefix p base stop state m28 [event base 28] m29 at h28
  have h29 := op29 b l29
  let m30 := writeAdvanced base 29 m29 .x12 (1#64)
  have l30 : Live p s base m30 30 := l29.written .x12 _ rfl rfl
  change Prefix p base stop state m29 [event base 29] m30 at h29
  have r30_12 : m30.regs.get? .x12 = some (1#64) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have h30 := op30 b l30 r30_12
  let m31 := writeAdvanced base 30 m30 .x12 ((1#64 <<< (11 : Nat)))
  have l31 : Live p s base m31 31 := l30.written .x12 _ rfl rfl
  change Prefix p base stop state m30 [event base 30] m31 at h30
  have r31_2 : m31.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have h31 := op31 b l31 r31_2
  let m32 := writeAdvanced base 31 m31 .x14 ((state.frame + 64#64))
  have l32 : Live p s base m32 32 := l31.written .x14 _ rfl rfl
  change Prefix p base stop state m31 [event base 31] m32 at h31
  have r32_2 : m32.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have h32 := op32 b l32 r32_2
  let m33 := writeAdvanced base 32 m32 .x15 ((state.frame + 192#64))
  have l33 : Live p s base m33 33 := l32.written .x15 _ rfl rfl
  change Prefix p base stop state m32 [event base 32] m33 at h32
  have h33 := op33 b l33
  let m34 := writeAdvanced base 33 m33 .x13 (64#64)
  have l34 : Live p s base m34 34 := l33.written .x13 _ rfl rfl
  change Prefix p base stop state m33 [event base 33] m34 at h33
  have h34 := op34 b l34
  let m35 := writeAdvanced base 34 m34 .x17 (207#64)
  have l35 : Live p s base m35 35 := l34.written .x17 _ rfl rfl
  change Prefix p base stop state m34 [event base 34] m35 at h34
  have r35_2 : m35.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_9 : m35.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_18 : m35.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_19 : m35.regs.get? .x19 = some (word state.request.index) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_20 : m35.regs.get? .x20 = some (state.request.socket) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_21 : m35.regs.get? .x21 = some (((state.events + word q.offset) + word q.count)) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_10 : m35.regs.get? .x10 = some (state.request.socket) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_11 : m35.regs.get? .x11 = some ((((state.events + word q.offset) + word q.count) + 64#64)) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_12 : m35.regs.get? .x12 = some ((1#64 <<< (11 : Nat))) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_13 : m35.regs.get? .x13 = some (64#64) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_14 : m35.regs.get? .x14 = some ((state.frame + 64#64)) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_15 : m35.regs.get? .x15 = some ((state.frame + 192#64)) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  have r35_17 : m35.regs.get? .x17 = some (207#64) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6,in7]
  exact ⟨m35,h23.append (h24.append (h25.append (h26.append (h27.append (h28.append (h29.append (h30.append (h31.append (h32.append (h33.append (h34))))))))))),l35,r35_2,r35_9,r35_18,r35_19,r35_20,r35_21,r35_10,r35_11,r35_12,r35_13,r35_14,r35_15,r35_17,mem26⟩

end Libp2p.ShellUdpRead.RISCV64
