import Proofs.StreamFindProtoRISCV64Setup
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.StreamFindProto.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)



def testTrace (b p : Address) :=
  [event b 10, event b 11 (some (p,8)), event b 12]

theorem testEntry {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} {e : Entry} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 10) (inv : Saved s t state query out q i)
    (inside : i < q.entries.length) (member : e ∈ q.entries)
    (field : mappedBytes (p.view s) (record state q i) 8 = BitVec.ofNat 64 e.length) :
    ∃ u, Prefix p base stop state query out q t (testTrace base (record state q i)) u ∧
      Live p s base u (if e.length = q.count then 13 else 22) ∧ Saved s u state query out q i := by
  have h10 := test10 b live inv.index inv.limit
  have ne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 q.entries.length :=
    mt (eq_word (by have := b.valid.limit; omega) (by have := b.valid.limit; omega)).mp (by omega)
  rw [if_neg ne] at h10
  let m11 := fallthrough base 10 t
  have l11 : Live p s base m11 11 := live.fallen rfl
  have ptr : m11.regs.get? .x13 = some (record state q i) :=
    (reg_fallen base 10 t _ (by decide) (by decide)).trans inv.cursor
  have h11 := field_prefix b l11.stable l11.image 11 l11.pc
    (ptr := record state q i) (address := record state q i) (.Regidx 5) (.Regidx 13) 0 rfl (BitVec.add_zero _)
    (.row i inside) (recordAligned b inside)
    (fun u regs => reg13 u _ (prep_read ptr regs (by decide))) .x5 rfl (by decide) put5
  have mem : m11.mem = s.mem := inv.mem
  have value : mappedBytes (p.view m11) (record state q i) 8 = BitVec.ofNat 64 e.length := by
    simpa only [Placement.view, mem] using field
  rw [value,observe11 _ _ _ ptr] at h11
  let m12 := writeAdvanced base 11 m11 .x5 (BitVec.ofNat 64 e.length)
  have l12 : Live p s base m12 12 := l11.written .x5 _ rfl rfl
  have len : m12.regs.get? .x5 = some (BitVec.ofNat 64 e.length) := read_written_same _ _ _ _ _ (by decide)
  have count : m12.regs.get? .x15 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m12,m11,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,inv.count]
  have h12 := test12 b l12 len count
  have eq := eq_word (i := e.length) (j := q.count)
    (by have := length_bound b.valid member; omega) (by have := count_bound b.valid; omega)
  have pre := h10.append (h11.append h12)
  by_cases same : e.length = q.count
  · rw [if_neg (fun h => h (eq.mpr same))] at pre
    rw [if_pos same]
    refine ⟨_,pre,l12.fallen rfl,⟨inv.mem,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m12,m11,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.cursor,inv.limit,inv.count,inv.data,inv.index]
  · rw [if_pos (mt eq.mp same)] at pre
    rw [if_neg same]
    refine ⟨_,pre,l12.jumped,⟨inv.mem,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m12,m11,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.cursor,inv.limit,inv.count,inv.data,inv.index]

theorem advance {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 22) (inv : Saved s t state query out q i) :
    ∃ u, Prefix p base stop state query out q t [event base 22,event base 23,event base 24] u ∧
      Live p s base u 10 ∧ Saved s u state query out q (i+1) := by
  have h22 := op22 b live inv.cursor
  let m23 := writeAdvanced base 22 t .x13 (record state q i + 136#64)
  have l23 : Live p s base m23 23 := live.written .x13 _ rfl rfl
  have index : m23.regs.get? .x17 = some (BitVec.ofNat 64 i) := by
    simp (disch := decide) only [m23,writeAdvanced,finishAt,prepared,read_put_other,inv.index]
  have h23 := op23 b l23 index
  let m24 := writeAdvanced base 23 m23 .x17 (BitVec.ofNat 64 i + 1#64)
  have l24 : Live p s base m24 24 := l23.written .x17 _ rfl rfl
  have h24 := back24 b l24
  refine ⟨_,h22.append (h23.append h24),l24.jumped,⟨inv.mem,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp (disch := decide) only [m24,m23,jumpAdvanced,writeAdvanced,finishAt,prepared,
    read_put,read_put_other,inv.outAt,inv.limit,inv.count,inv.data,record_next,BitVec.ofNat_add]

def pairTrace (b l r : Address) :=
  [event b 14,event b 15,event b 16,event b 17 (some (l,1)),event b 18 (some (r,1)),event b 19]

theorem readPair {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i j : Nat} {x y : BitVec 8} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 14) (inv : Saved s t state query out q i)
    (pos : t.regs.get? .x6 = some (BitVec.ofNat 64 j))
    (inside : i < q.entries.length) (bound : j < q.count) (small : j < 128)
    (left : (p.view s).byteAt (proposal query q + BitVec.ofNat 64 j) = x)
    (right : (p.view s).byteAt (record state q i + 8#64 + BitVec.ofNat 64 j) = y) :
    ∃ u, Prefix p base stop state query out q t
      (pairTrace base (proposal query q + BitVec.ofNat 64 j) (record state q i + 8#64 + BitVec.ofNat 64 j)) u ∧
      Live p s base u (if x = y then 20 else 22) ∧ Saved s u state query out q i ∧
      u.regs.get? .x6 = some (BitVec.ofNat 64 j) := by
  have h14 := test14 b live pos inv.count
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound b.valid; omega) (by have := count_bound b.valid; omega)).mp (by omega)
  rw [if_neg ne] at h14
  let m15 := fallthrough base 14 t
  have l15 : Live p s base m15 15 := live.fallen rfl
  have p15 : m15.regs.get? .x6 = some (BitVec.ofNat 64 j) :=
    (reg_fallen base 14 t _ (by decide) (by decide)).trans pos
  have d15 : m15.regs.get? .x16 = some (proposal query q) :=
    (reg_fallen base 14 t _ (by decide) (by decide)).trans inv.data
  have h15 := op15 b l15 d15 p15
  let m16 := writeAdvanced base 15 m15 .x7 (proposal query q + BitVec.ofNat 64 j)
  have l16 : Live p s base m16 16 := l15.written .x7 _ rfl rfl
  have p16 : m16.regs.get? .x6 = some (BitVec.ofNat 64 j) := by
    simp (disch := decide) only [m16,writeAdvanced,finishAt,prepared,read_put_other,p15]
  have d16 : m16.regs.get? .x13 = some (record state q i) := by
    simp (disch := decide) only [m16,m15,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,inv.cursor]
  have h16 := op16 b l16 d16 p16
  let m17 := writeAdvanced base 16 m16 .x28 (record state q i + BitVec.ofNat 64 j)
  have l17 : Live p s base m17 17 := l16.written .x28 _ rfl rfl
  have p17 : m17.regs.get? .x7 = some (proposal query q + BitVec.ofNat 64 j) := by
    simp (disch := decide) only [m17,m16,writeAdvanced,finishAt,prepared,read_put,read_put_other]
  have h17 := load_query b l17 p17 (.input j bound)
  have mem17 : m17.mem = s.mem := inv.mem
  have xval : mappedBytes (p.view m17) (proposal query q + BitVec.ofNat 64 j) 1 = x := by
    change (p.view m17).byteAt _ = _
    simpa only [Placement.view, mem17] using left
  rw [xval] at h17
  let m18 := writeAdvanced base 17 m17 .x7 (x.setWidth 64)
  have l18 : Live p s base m18 18 := l17.written .x7 _ rfl rfl
  have p18 : m18.regs.get? .x28 = some (record state q i + BitVec.ofNat 64 j) := by
    simp (disch := decide) only [m18,m17,writeAdvanced,finishAt,prepared,read_put,read_put_other]
  have addr : record state q i + BitVec.ofNat 64 j + 8#64 = record state q i + 8#64 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 j),← BitVec.add_assoc]
  have loan : Borrowed q state query (record state q i + BitVec.ofNat 64 j + 8#64) 1 := by
    rw [addr]; exact .byte i j inside small
  have h18 := load_record b l18 p18 loan
  have mem18 : m18.mem = s.mem := inv.mem
  have yval : mappedBytes (p.view m18) (record state q i + 8#64 + BitVec.ofNat 64 j) 1 = y := by
    change (p.view m18).byteAt _ = _
    simpa only [Placement.view,mem18] using right
  rw [addr,yval] at h18
  let m19 := writeAdvanced base 18 m18 .x28 (y.setWidth 64)
  have l19 : Live p s base m19 19 := l18.written .x28 _ rfl rfl
  have xreg : m19.regs.get? .x7 = some (x.setWidth 64) := by
    simp (disch := decide) only [m19,m18,writeAdvanced,finishAt,prepared,read_put,read_put_other]
  have yreg : m19.regs.get? .x28 = some (y.setWidth 64) := read_written_same _ _ _ _ _ (by decide)
  have h19 := test19 b l19 xreg yreg
  have pre := h14.append (h15.append (h16.append (h17.append (h18.append h19))))
  by_cases same : x = y
  · rw [if_neg (fun h => h (congrArg (BitVec.setWidth 64) same))] at pre
    rw [if_pos same]
    refine ⟨_,pre,l19.fallen rfl,⟨inv.mem,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m19,m18,m17,m16,m15,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.cursor,inv.limit,inv.count,inv.data,inv.index,pos]
  · have diff : x.setWidth 64 ≠ y.setWidth 64 := by
      intro h
      have a := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth] at a
      exact same (BitVec.eq_of_toNat_eq (by omega))
    rw [if_pos diff] at pre
    rw [if_neg same]
    refine ⟨_,pre,l19.jumped,⟨inv.mem,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m19,m18,m17,m16,m15,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.cursor,inv.limit,inv.count,inv.data,inv.index,pos]

end Libp2p.StreamFindProto.RISCV64
