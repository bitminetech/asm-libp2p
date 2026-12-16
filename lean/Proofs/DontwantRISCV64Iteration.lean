import Proofs.DontwantRISCV64Setup
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.Dontwant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)

theorem advance {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 27) (inv : Saved s t state query out q i) (inside : i < q.entries.length) :
    ∃ u, Prefix p base stop state query out q t [event base 27,event base 28,event base 29] u ∧
      Live p s base u 12 ∧ Saved s u state query out q (i+1) := by
  have h27 := op27 b live inv.cursor
  let m28 := writeAdvanced base 27 t .x13 (record state q i + 48)
  have l28 : Live p s base m28 28 := live.written .x13 _ rfl rfl
  have left : m28.regs.get? .x28 = some (BitVec.ofNat 64 (q.entries.length - i)) := by
    simp (disch := decide) only [m28,writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]
  have h28 := op28 b l28 left
  let m29 := writeAdvanced base 28 m28 .x28 (BitVec.ofNat 64 (q.entries.length - i) + (-1 : Address))
  have l29 : Live p s base m29 29 := l28.written .x28 _ rfl rfl
  have h29 := back29 b l29
  have down : BitVec.ofNat 64 (q.entries.length - i) + (-1 : Address) =
      BitVec.ofNat 64 (q.entries.length - (i+1)) := by
    rw [show q.entries.length - i = q.entries.length - (i+1)+1 by omega,BitVec.ofNat_add,
        ← BitVec.sub_eq_add_neg]
    exact BitVec.add_sub_cancel _ _
  refine ⟨_,h27.append (h28.append h29),l29.jumped,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp (disch := decide) only [m29,m28,writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor,record_step,down]

theorem empty {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 12) (inv : Saved s t state query out q i) (last : i = q.entries.length) :
    ∃ u, Prefix p base stop state query out q t [event base 12,event base 30,event base 31] u ∧
      Live p s base u 33 ∧ Found s u out 0 := by
  have h12 := test12 b live inv.slot
  rw [if_pos (by simp [last])] at h12
  let m30 := jumpAdvanced base 12 t (sitePC base 30)
  have l30 : Live p s base m30 30 := live.jumped
  have h30 := constant_prefix b l30.stable l30.image 30 l30.pc (.Regidx 17) .x17 (by decide)
    rfl 0 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h30
  let m31 := writeAdvanced base 30 m30 .x17 (0#64)
  have l31 : Live p s base m31 31 := l30.written .x17 _ rfl rfl
  have h31 := back31 b l31
  refine ⟨_,h12.append (h30.append h31),l31.jumped,⟨inv.mem,?_,?_⟩⟩
  all_goals simp (disch := decide) only [m31,m30,writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]
  rfl

theorem success {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 32) (inv : Saved s t state query out q i) :
    ∃ u, Prefix p base stop state query out q t [event base 32] u ∧
      Live p s base u 33 ∧ Found s u out 1 := by
  have h := constant_prefix b live.stable live.image 32 live.pc (.Regidx 17) .x17 (by decide)
    rfl 1 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h
  refine ⟨_,h,live.written .x17 _ rfl rfl,⟨inv.mem,?_,?_⟩⟩
  all_goals simp (disch := decide) only [writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]
  rfl

theorem readLength {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 12) (inv : Saved s t state query out q i)
    (inside : i < q.entries.length) (n : Address)
    (data : mappedBytes (p.view s) (record state q i + 8) 8 = n) :
    ∃ u, Prefix p base stop state query out q t
      [event base 12,event base 13 (some (record state q i+8,8)),event base 14] u ∧
      Live p s base u (if n = BitVec.ofNat 64 q.count then 15 else 27) ∧ Saved s u state query out q i := by
  have h12 := test12 b live inv.slot
  have nz : BitVec.ofNat 64 (q.entries.length - i) ≠ 0#64 := by
    intro h
    have := (eq_word (i:=q.entries.length - i) (j:=0) (by have := slots b.valid; omega) (by decide)).mp h
    omega
  rw [if_neg nz] at h12
  let m13 := fallthrough base 12 t
  have l13 : Live p s base m13 13 := live.fallen rfl
  have ptr : m13.regs.get? .x13 = some (record state q i) := by
    simp (disch := decide) only [m13,writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]
  have aligned : (record state q i + 8#64).toNat % 8 = 0 := by
    have fit := (within b.valid inside).1
    have span : state.toNat + q.extent ≤ 2^64 := b.stateExtent
    apply aligned_at (record state q i) 8 8 (Or.inr (Or.inr rfl)) (recordAligned b inside) (by decide)
    simp only [record,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  have h13 := field_prefix b l13.stable l13.image 13 l13.pc (ptr:=record state q i) (address:=record state q i + 8#64)
    (.Regidx 5) (.Regidx 13) 8 rfl rfl (.len i inside) aligned
    (fun u regs => reg13 u _ (prep_read ptr regs (by decide))) .x5 rfl (by decide) put5
  have mem : m13.mem = s.mem := inv.mem
  have val : mappedBytes (p.view m13) (record state q i + 8#64) 8 = n := by
    simpa only [Placement.view,mem] using data
  rw [val,observe13 _ _ _ ptr] at h13
  let m14 := writeAdvanced base 13 m13 .x5 n
  have l14 : Live p s base m14 14 := l13.written .x5 _ rfl rfl
  have count : m14.regs.get? .x15 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m14,m13,writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]
  have num : m14.regs.get? .x5 = some n := read_written_same _ _ _ _ _ (by decide)
  have h14 := test14 b l14 num count
  by_cases h : n = BitVec.ofNat 64 q.count
  · rw [if_neg (fun ne => ne h)] at h14
    rw [if_pos h]
    refine ⟨_,h12.append (h13.append h14),l14.fallen rfl,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m14,m13,writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]
  · rw [if_pos h] at h14
    rw [if_neg h]
    refine ⟨_,h12.append (h13.append h14),l14.jumped,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m14,m13,writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]

theorem age {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 15) (inv : Saved s t state query out q i)
    (inside : i < q.entries.length) (e : Entry)
    (data : mappedBytes (p.view s) (record state q i) 8 = e.stamp) :
    ∃ u, Prefix p base stop state query out q t
      [event base 15 (some (record state q i,8)),event base 16,event base 17] u ∧
      Live p s base u (if Dontwant.live q e then 18 else 27) ∧ Saved s u state query out q i := by
  have h15 := field_prefix b live.stable live.image 15 live.pc
    (ptr:=record state q i) (address:=record state q i)
    (.Regidx 5) (.Regidx 13) 0 rfl (BitVec.add_zero _) (.row i inside) (recordAligned b inside)
    (fun u regs => reg13 u _ (prep_read inv.cursor regs (by decide))) .x5 rfl (by decide) put5
  have val : mappedBytes (p.view t) (record state q i) 8 = e.stamp := by
    simpa only [Placement.view,inv.mem] using data
  rw [val,observe15 _ _ _ inv.cursor] at h15
  let m16 := writeAdvanced base 15 t .x5 e.stamp
  have l16 : Live p s base m16 16 := live.written .x5 _ rfl rfl
  have tick : m16.regs.get? .x30 = some q.now := by
    simp (disch := decide) only [m16,writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]
  have u16 : m16.regs.get? .x5 = some e.stamp := read_written_same _ _ _ _ _ (by decide)
  have h16 := op16 b l16 tick u16
  let m17 := writeAdvanced base 16 m16 .x5 (q.now - e.stamp)
  have l17 : Live p s base m17 17 := l16.written .x5 _ rfl rfl
  have ttl : m17.regs.get? .x31 = some q.ttl := by
    simp (disch := decide) only [m17,m16,writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]
  have u17 : m17.regs.get? .x5 = some (q.now - e.stamp) := read_written_same _ _ _ _ _ (by decide)
  have h17 := test17 b l17 u17 ttl
  by_cases h : Dontwant.live q e
  · rw [if_neg (show ¬¬(q.now - e.stamp < q.ttl) from fun ne => ne h)] at h17
    rw [if_pos h]
    refine ⟨_,h15.append (h16.append h17),l17.fallen rfl,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m17,m16,writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]
  · rw [if_pos (show ¬(q.now - e.stamp < q.ttl) from h)] at h17
    rw [if_neg h]
    refine ⟨_,h15.append (h16.append h17),l17.jumped,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m17,m16,writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]

theorem beginBytes {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 18) (inv : Saved s t state query out q i) :
    ∃ u, Prefix p base stop state query out q t [event base 18] u ∧
      Live p s base u 19 ∧ Saved s u state query out q i ∧ u.regs.get? .x6 = some 0#64 := by
  have h := constant_prefix b live.stable live.image 18 live.pc (.Regidx 6) .x6 (by decide)
    rfl 0 rfl put6
  rw [observe_quiet _ _ _ (by decide)] at h
  refine ⟨_,h,live.written .x6 _ rfl rfl,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (disch := decide) only [writeAdvanced,fallthrough,jumpAdvanced,finishAt,prepared,read_put,read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor]
  rfl

end Libp2p.Dontwant.RISCV64
