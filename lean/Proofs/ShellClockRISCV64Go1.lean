import Proofs.ShellClockRISCV64Control
namespace Libp2p.ShellClock.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v : Machine} {base state stop : Address} {q : Samples}

open Libp2p.ShellAddress.RISCV64 (aligned_at)

theorem go1 (b : Boundary p s base state stop) (live : Live p s base t 6)
    (ptr : t.regs.get? .x16 = some state)
    (val8 : mappedBytes (p.view t) (state+8) 8 = q.sec)
    (val16 : mappedBytes (p.view t) (state+16) 8 = q.nano) :
    ∃ u, Prefix p base stop state t
      [event base 6 (some ((state+8#64),8)),event base 7 (some ((state+16#64),8)),event base 8,event base 9,event base 10,event base 11,event base 12,event base 13 (some ((state+40#64),8)),event base 14,event base 15 (some (state,8)),event base 16,event base 17,event base 18] u ∧
      Live p s base u 19 ∧ arguments state u 19 ∧ u.regs.get? .x16 = some state ∧
      u.mem = (store p (store p t (state+40) (monotonic q.sec q.nano)) state ((monotonic q.sec q.nano) / 1000)).mem := by
  let m6 := t
  have l6 : Live p s base m6 6 := live
  have r6_16 : m6.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h6 := field_prefix b l6.stable l6.image 6 l6.pc
    (ptr := state) (address := state + 8#64) (.Regidx 13) (.Regidx 16) 8 rfl rfl
    (loan := Borrowed.low) (aligned_at state 8 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide)
      (by have span : state.toNat + 56 ≤ 2^64 := b.stateExtent; omega))
    (fun u regs => reg16 u _ (prep_read r6_16 regs (by decide))) .x13 rfl (by decide) put13
  have v6 : mappedBytes (p.view m6) (state+8#64) 8 = q.sec := val8
  rw [v6, observe6 _ _ _ r6_16] at h6
  let m7 := writeAdvanced base 6 m6 .x13 (q.sec)
  have l7 : Live p s base m7 7 := l6.written .x13 _ rfl rfl
  change Prefix p base stop state m6 [event base 6 (some ((state+8#64),8))] m7 at h6
  have r7_16 : m7.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h7 := field_prefix b l7.stable l7.image 7 l7.pc
    (ptr := state) (address := state + 16#64) (.Regidx 14) (.Regidx 16) 16 rfl rfl
    (loan := Borrowed.high) (aligned_at state 16 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide)
      (by have span : state.toNat + 56 ≤ 2^64 := b.stateExtent; omega))
    (fun u regs => reg16 u _ (prep_read r7_16 regs (by decide))) .x14 rfl (by decide) put14
  have v7 : mappedBytes (p.view m7) (state+16#64) 8 = q.nano := val16
  rw [v7, observe7 _ _ _ r7_16] at h7
  let m8 := writeAdvanced base 7 m7 .x14 (q.nano)
  have l8 : Live p s base m8 8 := l7.written .x14 _ rfl rfl
  change Prefix p base stop state m7 [event base 7 (some ((state+16#64),8))] m8 at h7
  have h8 := constant_prefix b l8.stable l8.image 8 l8.pc (.Regidx 15) .x15 (by decide) rfl 1000 rfl put15
  rw [observe_quiet _ _ _ (by decide)] at h8
  let m9 := writeAdvanced base 8 m8 .x15 (1000#64)
  have l9 : Live p s base m9 9 := l8.written .x15 _ rfl rfl
  change Prefix p base stop state m8 [event base 8] m9 at h8
  have r9_13 : m9.regs.get? .x13 = some (q.sec) := by
    simp (disch := decide) only [m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r9_15 : m9.regs.get? .x15 = some (1000#64) := by
    simp (disch := decide) only [m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h9 := op9 b l9 r9_13 r9_15
  let m10 := writeAdvanced base 9 m9 .x13 (q.sec * 1000#64)
  have l10 : Live p s base m10 10 := l9.written .x13 _ rfl rfl
  change Prefix p base stop state m9 [event base 9] m10 at h9
  have r10_13 : m10.regs.get? .x13 = some (q.sec * 1000#64) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r10_15 : m10.regs.get? .x15 = some (1000#64) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h10 := op10 b l10 r10_13 r10_15
  rw [BitVec.mul_assoc,show 1000#64 * 1000#64 = 1000000#64 by decide] at h10
  let m11 := writeAdvanced base 10 m10 .x13 (q.sec * 1000000#64)
  have l11 : Live p s base m11 11 := l10.written .x13 _ rfl rfl
  change Prefix p base stop state m10 [event base 10] m11 at h10
  have r11_14 : m11.regs.get? .x14 = some (q.nano) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r11_15 : m11.regs.get? .x15 = some (1000#64) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h11 := op11 b l11 r11_14 r11_15
  let m12 := writeAdvanced base 11 m11 .x14 (q.nano / 1000#64)
  have l12 : Live p s base m12 12 := l11.written .x14 _ rfl rfl
  change Prefix p base stop state m11 [event base 11] m12 at h11
  have r12_13 : m12.regs.get? .x13 = some (q.sec * 1000000#64) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r12_14 : m12.regs.get? .x14 = some (q.nano / 1000#64) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h12 := op12 b l12 r12_13 r12_14
  let m13 := writeAdvanced base 12 m12 .x13 (monotonic q.sec q.nano)
  have l13 : Live p s base m13 13 := l12.written .x13 _ rfl rfl
  change Prefix p base stop state m12 [event base 12] m13 at h12
  have r13_16 : m13.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r13_13 : m13.regs.get? .x13 = some (monotonic q.sec q.nano) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h13 := store_prefix b .us 13 l13 (word := monotonic q.sec q.nano) (ptr := state)
    (.Regidx 13) (.Regidx 16) 40 rfl rfl
    (fun u regs => reg16 u _ (prep_read r13_16 regs (by decide)))
    (fun u regs => reg13 u _ (prep_read r13_13 regs (by decide)))
  rw [observe13 _ _ _ r13_16] at h13
  let m14 := stored 13 base (p.physical (state+40#64)) (monotonic q.sec q.nano) m13
  have l14 : Live p s base m14 14 := l13.stored_next b .us _ rfl
  have mem13 := stored_memory (p:=p) (t:=m13) 13 base (state+40#64) (monotonic q.sec q.nano) (show m13.mem = t.mem from rfl)
  have r14_13 : m14.regs.get? .x13 = some (monotonic q.sec q.nano) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r14_15 : m14.regs.get? .x15 = some (1000#64) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h14 := op14 b l14 r14_13 r14_15
  let m15 := writeAdvanced base 14 m14 .x13 ((monotonic q.sec q.nano) / 1000)
  have l15 : Live p s base m15 15 := l14.written .x13 _ rfl rfl
  change Prefix p base stop state m14 [event base 14] m15 at h14
  have r15_16 : m15.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r15_13 : m15.regs.get? .x13 = some ((monotonic q.sec q.nano) / 1000) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h15 := store_prefix b .ms 15 l15 (word := (monotonic q.sec q.nano) / 1000) (ptr := state)
    (.Regidx 13) (.Regidx 16) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg16 u _ (prep_read r15_16 regs (by decide)))
    (fun u regs => reg13 u _ (prep_read r15_13 regs (by decide)))
  rw [observe15 _ _ _ r15_16] at h15
  let m16 := stored 15 base (p.physical state) ((monotonic q.sec q.nano) / 1000) m15
  have l16 : Live p s base m16 16 := l15.stored_next b .ms _ rfl
  have mem15 := stored_memory (p:=p) (t:=m15) 15 base state ((monotonic q.sec q.nano) / 1000) mem13
  have h16 := constant_prefix b l16.stable l16.image 16 l16.pc (.Regidx 10) .x10 (by decide) rfl 0 rfl put10
  rw [observe_quiet _ _ _ (by decide)] at h16
  let m17 := writeAdvanced base 16 m16 .x10 (0#64)
  have l17 : Live p s base m17 17 := l16.written .x10 _ rfl rfl
  change Prefix p base stop state m16 [event base 16] m17 at h16
  have r17_16 : m17.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h17 := op17 b l17 r17_16
  let m18 := writeAdvanced base 17 m17 .x11 (state+8#64)
  have l18 : Live p s base m18 18 := l17.written .x11 _ rfl rfl
  change Prefix p base stop state m17 [event base 17] m18 at h17
  have h18 := constant_prefix b l18.stable l18.image 18 l18.pc (.Regidx 17) .x17 (by decide) rfl 113 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h18
  let m19 := writeAdvanced base 18 m18 .x17 (113#64)
  have l19 : Live p s base m19 19 := l18.written .x17 _ rfl rfl
  change Prefix p base stop state m18 [event base 18] m19 at h18
  have r19_10 : m19.regs.get? .x10 = some (0#64) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r19_11 : m19.regs.get? .x11 = some (state+8#64) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r19_17 : m19.regs.get? .x17 = some (113#64) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r19_16 : m19.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  refine ⟨m19,h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13.append (h14.append (h15.append (h16.append (h17.append (h18)))))))))))),l19,?_,r19_16,mem15⟩
  exact ⟨r19_10,r19_11,r19_17⟩

end Libp2p.ShellClock.RISCV64
