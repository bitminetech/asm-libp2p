import Proofs.DontwantAccess
import Proofs.DontwantRISCV64Return
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.Dontwant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)


structure Saved (s t : Machine) (state query out : Address) (q : Request) (i : Nat) : Prop where
  mem : t.mem = s.mem
  outAt : t.regs.get? .x12 = some out
  count : t.regs.get? .x15 = some (BitVec.ofNat 64 q.count)
  data : t.regs.get? .x16 = some (proposal query q)
  slot : t.regs.get? .x28 = some (BitVec.ofNat 64 (q.entries.length - i))
  now : t.regs.get? .x30 = some q.now
  ttl : t.regs.get? .x31 = some q.ttl
  cursor : t.regs.get? .x13 = some (record state q i)

structure Found (s t : Machine) (out value : Address) : Prop where
  mem : t.mem = s.mem
  outAt : t.regs.get? .x12 = some out
  result : t.regs.get? .x17 = some value

theorem recordAligned {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) {i : Nat}
    (inside : i < q.entries.length) : (record state q i).toNat % 8 = 0 := by
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  obtain ⟨fit,a⟩ := within b.valid inside
  exact aligned_at state _ 8 (Or.inr (Or.inr rfl)) b.stateAligned a (by omega)

theorem setup {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ t, Prefix p base stop state query out q s (headerTrace base state out) t ∧
      Live p s base t 12 ∧ Saved s t state query out q 0 := by
  let m0 := s
  have l0 : Live p s base m0 0 :=
    ⟨Stable.refl p s, b.image, by simpa [m0, sitePC, siteAt, sites] using b.pc⟩
  obtain ⟨num,start,now,ttl,peer,count,_,_⟩ := b.data
  have stateSpan : state.toNat + q.extent ≤ 2^64 := b.stateExtent
  have head := header_bound b.valid
  have requestSpan : out.toNat + 16 ≤ 2^64 := b.requestExtent
  have ptr0 : m0.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have h0 := field_prefix b l0.stable l0.image 0 l0.pc
    (ptr := state) (address := state + 1176#64) (.Regidx 28) (.Regidx 10) 1176 rfl rfl
    (.header 1176 (by simp)) (aligned_at state 1176 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide) (by omega))
    (fun u regs => reg10 u _ (prep_read ptr0 regs (by decide))) .x28 rfl (by decide) put28
  have value0 : mappedBytes (p.view m0) (state + 1176#64) 8 = BitVec.ofNat 64 q.entries.length := num
  rw [value0,observe0 _ _ _ ptr0] at h0
  let m1 := writeAdvanced base 0 m0 .x28 (BitVec.ofNat 64 q.entries.length)
  have l1 : Live p s base m1 1 := l0.written .x28 _ rfl rfl
  have ptr1 : m1.regs.get? .x12 = some (out) := by
    simp (disch := decide) only [m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have h1 := field_prefix b l1.stable l1.image 1 l1.pc
    (ptr := out) (address := out) (.Regidx 14) (.Regidx 12) 0 rfl (BitVec.add_zero _)
    (.peer) b.outAligned
    (fun u regs => reg12 u _ (prep_read ptr1 regs (by decide))) .x14 rfl (by decide) put14
  have value1 : mappedBytes (p.view m1) (out) 8 = BitVec.ofNat 64 q.peer := peer
  rw [value1,observe1 _ _ _ ptr1] at h1
  let m2 := writeAdvanced base 1 m1 .x14 (BitVec.ofNat 64 q.peer)
  have l2 : Live p s base m2 2 := l1.written .x14 _ rfl rfl
  have ptr2 : m2.regs.get? .x14 = some (BitVec.ofNat 64 q.peer) := by
    simp (disch := decide) only [m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have right2 : m2.regs.get? .x28 = some (BitVec.ofNat 64 q.entries.length) := by
    simp (disch := decide) only [m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have h2 := op2 b l2 ptr2 right2
  let m3 := writeAdvanced base 2 m2 .x14 (BitVec.ofNat 64 q.peer * BitVec.ofNat 64 q.entries.length)
  have l3 : Live p s base m3 3 := l2.written .x14 _ rfl rfl
  have ptr3 : m3.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have h3 := field_prefix b l3.stable l3.image 3 l3.pc
    (ptr := state) (address := state + 1480#64) (.Regidx 13) (.Regidx 10) 1480 rfl rfl
    (.header 1480 (by simp)) (aligned_at state 1480 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide) (by omega))
    (fun u regs => reg10 u _ (prep_read ptr3 regs (by decide))) .x13 rfl (by decide) put13
  have value3 : mappedBytes (p.view m3) (state + 1480#64) 8 = BitVec.ofNat 64 q.start := start
  rw [value3,observe3 _ _ _ ptr3] at h3
  let m4 := writeAdvanced base 3 m3 .x13 (BitVec.ofNat 64 q.start)
  have l4 : Live p s base m4 4 := l3.written .x13 _ rfl rfl
  have h4 := constant_prefix b l4.stable l4.image 4 l4.pc (.Regidx 29) .x29 (by decide)
    rfl 48 rfl put29
  rw [observe_quiet _ _ _ (by decide)] at h4
  let m5 := writeAdvanced base 4 m4 .x29 (48#64)
  have l5 : Live p s base m5 5 := l4.written .x29 _ rfl rfl
  have ptr5 : m5.regs.get? .x14 = some (BitVec.ofNat 64 q.peer * BitVec.ofNat 64 q.entries.length) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have right5 : m5.regs.get? .x29 = some (48#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have h5 := op5 b l5 ptr5 right5
  let m6 := writeAdvanced base 5 m5 .x14 ((BitVec.ofNat 64 q.peer * BitVec.ofNat 64 q.entries.length) * 48)
  have l6 : Live p s base m6 6 := l5.written .x14 _ rfl rfl
  have ptr6 : m6.regs.get? .x13 = some (BitVec.ofNat 64 q.start) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have right6 : m6.regs.get? .x14 = some ((BitVec.ofNat 64 q.peer * BitVec.ofNat 64 q.entries.length) * 48) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have h6 := op6 b l6 ptr6 right6
  let m7 := writeAdvanced base 6 m6 .x13 (BitVec.ofNat 64 q.start + (BitVec.ofNat 64 q.peer * BitVec.ofNat 64 q.entries.length) * 48)
  have l7 : Live p s base m7 7 := l6.written .x13 _ rfl rfl
  have ptr7 : m7.regs.get? .x13 = some (BitVec.ofNat 64 q.start + (BitVec.ofNat 64 q.peer * BitVec.ofNat 64 q.entries.length) * 48) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have right7 : m7.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have h7 := op7 b l7 ptr7 right7
  let m8 := writeAdvanced base 7 m7 .x13 ((BitVec.ofNat 64 q.start + (BitVec.ofNat 64 q.peer * BitVec.ofNat 64 q.entries.length) * 48) + state)
  have l8 : Live p s base m8 8 := l7.written .x13 _ rfl rfl
  have ptr8 : m8.regs.get? .x12 = some (out) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have h8 := field_prefix b l8.stable l8.image 8 l8.pc
    (ptr := out) (address := out + 8#64) (.Regidx 15) (.Regidx 12) 8 rfl rfl
    (.count) (aligned_at out 8 8 (Or.inr (Or.inr rfl)) b.outAligned (by decide) (by omega))
    (fun u regs => reg12 u _ (prep_read ptr8 regs (by decide))) .x15 rfl (by decide) put15
  have value8 : mappedBytes (p.view m8) (out + 8#64) 8 = BitVec.ofNat 64 q.count := count
  rw [value8,observe8 _ _ _ ptr8] at h8
  let m9 := writeAdvanced base 8 m8 .x15 (BitVec.ofNat 64 q.count)
  have l9 : Live p s base m9 9 := l8.written .x15 _ rfl rfl
  have ptr9 : m9.regs.get? .x11 = some (query) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have h9 := op9 b l9 rfl ptr9
  let m10 := writeAdvanced base 9 m9 .x16 (0#64 + query)
  have l10 : Live p s base m10 10 := l9.written .x16 _ rfl rfl
  have ptr10 : m10.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have h10 := field_prefix b l10.stable l10.image 10 l10.pc
    (ptr := state) (address := state + 1568#64) (.Regidx 30) (.Regidx 10) 1568 rfl rfl
    (.header 1568 (by simp)) (aligned_at state 1568 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide) (by omega))
    (fun u regs => reg10 u _ (prep_read ptr10 regs (by decide))) .x30 rfl (by decide) put30
  have value10 : mappedBytes (p.view m10) (state + 1568#64) 8 = q.now := now
  rw [value10,observe10 _ _ _ ptr10] at h10
  let m11 := writeAdvanced base 10 m10 .x30 (q.now)
  have l11 : Live p s base m11 11 := l10.written .x30 _ rfl rfl
  have ptr11 : m11.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put,read_put_other,b.queryPointer,b.statePointer,b.outPointer]
  have h11 := field_prefix b l11.stable l11.image 11 l11.pc
    (ptr := state) (address := state + 1184#64) (.Regidx 31) (.Regidx 10) 1184 rfl rfl
    (.header 1184 (by simp)) (aligned_at state 1184 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide) (by omega))
    (fun u regs => reg10 u _ (prep_read ptr11 regs (by decide))) .x31 rfl (by decide) put31
  have value11 : mappedBytes (p.view m11) (state + 1184#64) 8 = q.ttl := ttl
  rw [value11,observe11 _ _ _ ptr11] at h11
  let m12 := writeAdvanced base 11 m11 .x31 (q.ttl)
  have l12 : Live p s base m12 12 := l11.written .x31 _ rfl rfl
  refine ⟨m12,h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11))))))))))),l12,⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp (disch := decide) [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0,writeAdvanced,finishAt,prepared,read_put_other,
    read_put,b.outPointer,proposal,record_start,BitVec.add_comm]

end Libp2p.Dontwant.RISCV64
