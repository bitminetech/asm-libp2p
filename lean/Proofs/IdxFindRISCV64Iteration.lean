import Proofs.IdxFindRISCV64Setup
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.IdxFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)



structure Probed (s t : Machine) (state query out : Address) (q : Request) (i : Nat) :
    Prop extends Saved s t state query out q i where
  cursor : t.regs.get? .x13 = some (record state q i)
  index : t.regs.get? .x17 = some (BitVec.ofNat 64 (row q i))

theorem readSlot {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 9) (inv : Saved s t state query out q i) :
    ∃ u, Prefix p base stop state query out q t
      [event base 9,event base 10,event base 11 (some (cell state q i,4))] u ∧
      Live p s base u 12 ∧ Saved s u state query out q i ∧
      u.regs.get? .x17 = some ((mappedBytes (p.view s) (cell state q i) 4).setWidth 64) := by
  let m9 := t
  have l9 := live
  have h9 := op9 b live inv.slot
  let m10 := writeAdvanced base 9 m9 .x5 (BitVec.ofNat 64 (pos q i) <<< (2 : Nat))
  have l10 : Live p s base m10 10 := l9.written .x5 _ rfl rfl
  have v10 : m10.regs.get? .x5 = some (BitVec.ofNat 64 (pos q i) <<< (2 : Nat)) := read_written_same _ _ _ _ _ (by decide)
  have idx : m10.regs.get? .x14 = some (state + BitVec.ofNat 64 q.index) := by
    simp (disch := decide) only [m10,m9,writeAdvanced,finishAt,prepared,read_put_other,inv.idx]
  have h10 := op10 b l10 v10 idx
  have cellAddr : (BitVec.ofNat 64 (pos q i) <<< (2 : Nat)) + (state + BitVec.ofNat 64 q.index) =
      cell state q i := by
    rw [cell,BitVec.shiftLeft_eq_mul_twoPow,BitVec.add_comm,BitVec.add_assoc,BitVec.ofNat_add,BitVec.ofNat_mul]
    rfl
  rw [cellAddr] at h10
  let m11 := writeAdvanced base 10 m10 .x5 (cell state q i)
  have l11 : Live p s base m11 11 := l10.written .x5 _ rfl rfl
  have v11 : m11.regs.get? .x5 = some (cell state q i) := read_written_same _ _ _ _ _ (by decide)
  have h11 := load_slot b l11 v11 (slotAligned b i) (.slot i)
  have mem11 : m11.mem = s.mem := inv.mem
  have same : mappedBytes (p.view m11) (cell state q i) 4 = mappedBytes (p.view s) (cell state q i) 4 := by
    simp only [Placement.view,mem11]
  rw [same] at h11
  refine ⟨_,h9.append (h10.append h11),l11.written .x17 _ rfl rfl,
    ⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_⟩,read_written_same _ _ _ _ _ (by decide)⟩
  all_goals simp (disch := decide) only [m11,m10,m9,writeAdvanced,finishAt,prepared,read_put_other,
    inv.outAt,inv.idx,inv.limit,inv.count,inv.data,inv.stride,inv.table,inv.slot]

def testTrace (b state : Address) (q : Request) (i : Nat) :=
  [event b 9,event b 10,event b 11 (some (cell state q i,4)),event b 12,event b 13,event b 14,event b 15,event b 16 (some (record state q i,8)),event b 17]

theorem testEntry {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} {e : Entry} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 9) (inv : Saved s t state query out q i)
    (inside : i < q.entries.length) (member : e ∈ q.entries)
    (atRow : row q i = e.index)
    (used : mappedBytes (p.view s) (cell state q i) 4 = BitVec.ofNat 32 (e.index+1))
    (field : mappedBytes (p.view s) (record state q i) 8 = BitVec.ofNat 64 e.length) :
    ∃ u, Prefix p base stop state query out q t (testTrace base state q i) u ∧
      Live p s base u (if e.length = q.count then 18 else 27) ∧ Probed s u state query out q i := by
  obtain ⟨m12,h,l12,a,word⟩ := readSlot b live inv
  obtain ⟨wide,nz⟩ := cell_word (entry_small b.valid member)
  rw [used,wide] at word
  have h12 := test12 b l12 word
  change BitVec.ofNat 64 e.index + 1 ≠ 0#64 at nz
  rw [if_neg nz] at h12
  let m13 := fallthrough base 12 m12
  have l13 : Live p s base m13 13 := l12.fallen rfl
  have val : m13.regs.get? .x17 = some (BitVec.ofNat 64 e.index + 1) :=
    (reg_fallen base 12 m12 _ (by decide) (by decide)).trans word
  have h13 := op13 b l13 val
  have dec : BitVec.ofNat 64 e.index + 1 + (-1 : Address) = BitVec.ofNat 64 (row q i) := by
    rw [atRow,←BitVec.sub_eq_add_neg,BitVec.add_sub_cancel]
  rw [dec] at h13
  let m14 := writeAdvanced base 13 m13 .x17 (BitVec.ofNat 64 (row q i))
  have l14 : Live p s base m14 14 := l13.written .x17 _ rfl rfl
  have v14 : m14.regs.get? .x17 = some (BitVec.ofNat 64 (row q i)) := read_written_same _ _ _ _ _ (by decide)
  have stride : m14.regs.get? .x29 = some (BitVec.ofNat 64 q.stride) := by
    simp (disch := decide) only [m14,m13,writeAdvanced,fallthrough,finishAt,prepared,read_put_other,a.stride]
  have h14 := op14 b l14 v14 stride
  let m15 := writeAdvanced base 14 m14 .x13 (BitVec.ofNat 64 (row q i) * BitVec.ofNat 64 q.stride)
  have l15 : Live p s base m15 15 := l14.written .x13 _ rfl rfl
  have v15 : m15.regs.get? .x13 = some (BitVec.ofNat 64 (row q i) * BitVec.ofNat 64 q.stride) := read_written_same _ _ _ _ _ (by decide)
  have table : m15.regs.get? .x30 = some (state + BitVec.ofNat 64 q.table) := by
    simp (disch := decide) only [m15,m14,m13,writeAdvanced,fallthrough,finishAt,prepared,read_put_other,a.table]
  have h15 := op15 b l15 v15 table
  have addr : BitVec.ofNat 64 (row q i) * BitVec.ofNat 64 q.stride + (state + BitVec.ofNat 64 q.table) =
      record state q i := by
    rw [record,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm,BitVec.add_assoc]
  rw [addr] at h15
  let m16 := writeAdvanced base 15 m15 .x13 (record state q i)
  have l16 : Live p s base m16 16 := l15.written .x13 _ rfl rfl
  have v16 : m16.regs.get? .x13 = some (record state q i) := read_written_same _ _ _ _ _ (by decide)
  have h16 := field_prefix b l16.stable l16.image 16 l16.pc
    (ptr := record state q i) (address := record state q i) (.Regidx 5) (.Regidx 13) 0 rfl (BitVec.add_zero _)
    (.row i inside) (recordAligned b inside)
    (fun u regs => reg13 u _ (prep_read v16 regs (by decide))) .x5 rfl (by decide) put5
  have mem16 : m16.mem = s.mem := a.mem
  have value16 : mappedBytes (p.view m16) (record state q i) 8 = BitVec.ofNat 64 e.length := by
    simpa only [Placement.view,mem16] using field
  rw [value16,observe16 _ _ _ v16] at h16
  let m17 := writeAdvanced base 16 m16 .x5 (BitVec.ofNat 64 e.length)
  have l17 : Live p s base m17 17 := l16.written .x5 _ rfl rfl
  have v17 : m17.regs.get? .x5 = some (BitVec.ofNat 64 e.length) := read_written_same _ _ _ _ _ (by decide)
  have count : m17.regs.get? .x15 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,a.count]
  have h17 := test17 b l17 v17 count
  have eq := eq_word (i := e.length) (j := q.count)
    (by have := length_bound b.valid member; omega) (by have := count_bound b.valid; omega)
  have pre := h.append (h12.append (h13.append (h14.append (h15.append (h16.append h17)))))
  by_cases same : e.length = q.count
  · rw [if_neg (fun h => h (eq.mpr same))] at pre
    rw [if_pos same]
    refine ⟨_,pre,l17.fallen rfl,⟨⟨a.mem,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m17,m16,m15,m14,m13,jumpAdvanced,fallthrough,writeAdvanced,finishAt,
      prepared,read_put_other,read_put,a.outAt,a.idx,a.limit,a.count,a.data,a.slot,a.stride,a.table]
  · rw [if_pos (mt eq.mp same)] at pre
    rw [if_neg same]
    refine ⟨_,pre,l17.jumped,⟨⟨a.mem,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m17,m16,m15,m14,m13,jumpAdvanced,fallthrough,writeAdvanced,finishAt,
      prepared,read_put_other,read_put,a.outAt,a.idx,a.limit,a.count,a.data,a.slot,a.stride,a.table]

private theorem wrap {q : Request} (v : Valid q) (i : Nat) :
    let next := BitVec.ofNat 64 (pos q i) + 1
    next * ShellRoom.RISCV64.borrow next (BitVec.ofNat 64 q.slots) =
      BitVec.ofNat 64 (pos q (i+1)) := by
  have lt := position_bound v i
  have lim := v.slots
  have test : BitVec.ofNat 64 (pos q i) + 1 < BitVec.ofNat 64 q.slots ↔ pos q i + 1 < q.slots := by
    change BitVec.ofNat 64 (pos q i) + BitVec.ofNat 64 1 < _ ↔ _
    rw [←BitVec.ofNat_add,BitVec.lt_def]
    simp only [BitVec.toNat_ofNat]
    omega
  dsimp only [ShellRoom.RISCV64.borrow]
  rw [step_pos v]
  simp only [test]
  split <;> split <;> first | omega | simp [BitVec.ofNat_add]

theorem advance {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i : Nat} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 27) (inv : Saved s t state query out q i) :
    ∃ u, Prefix p base stop state query out q t [event base 27,event base 28,event base 29,event base 30] u ∧
      Live p s base u 9 ∧ Saved s u state query out q (i+1) := by
  let m27 := t
  have l27 := live
  have h27 := op27 b live inv.slot
  let m28 := writeAdvanced base 27 m27 .x28 (BitVec.ofNat 64 (pos q i) + 1)
  have l28 : Live p s base m28 28 := l27.written .x28 _ rfl rfl
  have v28 : m28.regs.get? .x28 = some (BitVec.ofNat 64 (pos q i) + 1) := read_written_same _ _ _ _ _ (by decide)
  have limit : m28.regs.get? .x31 = some (BitVec.ofNat 64 q.slots) := by
    simp (disch := decide) only [m28,m27,writeAdvanced,finishAt,prepared,read_put_other,inv.limit]
  have h28 := op28 b l28 v28 limit
  let m29 := writeAdvanced base 28 m28 .x5 (ShellRoom.RISCV64.borrow (BitVec.ofNat 64 (pos q i) + 1) (BitVec.ofNat 64 q.slots))
  have l29 : Live p s base m29 29 := l28.written .x5 _ rfl rfl
  have v29 : m29.regs.get? .x5 = some (ShellRoom.RISCV64.borrow (BitVec.ofNat 64 (pos q i) + 1) (BitVec.ofNat 64 q.slots)) := read_written_same _ _ _ _ _ (by decide)
  have slot : m29.regs.get? .x28 = some (BitVec.ofNat 64 (pos q i) + 1) := by
    simp (disch := decide) only [m29,writeAdvanced,finishAt,prepared,read_put_other,v28]
  have h29 := op29 b l29 slot v29
  have next := wrap b.valid i
  dsimp only at next
  rw [next] at h29
  let m30 := writeAdvanced base 29 m29 .x28 (BitVec.ofNat 64 (pos q (i+1)))
  have l30 : Live p s base m30 30 := l29.written .x28 _ rfl rfl
  have h30 := back30 b l30
  refine ⟨_,h27.append (h28.append (h29.append h30)),l30.jumped,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp (disch := decide) only [m30,m29,m28,m27,jumpAdvanced,writeAdvanced,finishAt,prepared,
    read_put,read_put_other,inv.outAt,inv.idx,inv.limit,inv.count,inv.data,inv.stride,inv.table]

def pairTrace (b l r : Address) :=
  [event b 19,event b 20,event b 21,event b 22 (some (l,1)),event b 23 (some (r,1)),event b 24]

theorem readPair {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i j : Nat} {x y : BitVec 8} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 19) (inv : Probed s t state query out q i)
    (pos : t.regs.get? .x6 = some (BitVec.ofNat 64 j))
    (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : (p.view s).byteAt (proposal query q + BitVec.ofNat 64 j) = x)
    (right : (p.view s).byteAt (record state q i + 8#64 + BitVec.ofNat 64 j) = y) :
    ∃ u, Prefix p base stop state query out q t
      (pairTrace base (proposal query q + BitVec.ofNat 64 j) (record state q i + 8#64 + BitVec.ofNat 64 j)) u ∧
      Live p s base u (if x = y then 25 else 27) ∧ Probed s u state query out q i ∧
      u.regs.get? .x6 = some (BitVec.ofNat 64 j) := by
  have h19 := test19 b live pos inv.count
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound b.valid; omega) (by have := count_bound b.valid; omega)).mp (by omega)
  rw [if_neg ne] at h19
  let m20 := fallthrough base 19 t
  have l20 : Live p s base m20 20 := live.fallen rfl
  have p20 : m20.regs.get? .x6 = some (BitVec.ofNat 64 j) :=
    (reg_fallen base 19 t _ (by decide) (by decide)).trans pos
  have d20 : m20.regs.get? .x16 = some (proposal query q) :=
    (reg_fallen base 19 t _ (by decide) (by decide)).trans inv.data
  have h20 := op20 b l20 d20 p20
  let m21 := writeAdvanced base 20 m20 .x7 (proposal query q + BitVec.ofNat 64 j)
  have l21 : Live p s base m21 21 := l20.written .x7 _ rfl rfl
  have p21 : m21.regs.get? .x6 = some (BitVec.ofNat 64 j) := by
    simp (disch := decide) only [m21,writeAdvanced,finishAt,prepared,read_put_other,p20]
  have d21 : m21.regs.get? .x13 = some (record state q i) := by
    simp (disch := decide) only [m21,m20,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,inv.cursor]
  have h21 := op21 b l21 d21 p21
  let m22 := writeAdvanced base 21 m21 .x10 (record state q i + BitVec.ofNat 64 j)
  have l22 : Live p s base m22 22 := l21.written .x10 _ rfl rfl
  have p22 : m22.regs.get? .x7 = some (proposal query q + BitVec.ofNat 64 j) := by
    simp (disch := decide) only [m22,m21,writeAdvanced,finishAt,prepared,read_put,read_put_other]
  have h22 := load_query b l22 p22 (.input j bound)
  have mem22 : m22.mem = s.mem := inv.mem
  have xval : mappedBytes (p.view m22) (proposal query q + BitVec.ofNat 64 j) 1 = x := by
    change (p.view m22).byteAt _ = _
    simpa only [Placement.view, mem22] using left
  rw [xval] at h22
  let m23 := writeAdvanced base 22 m22 .x7 (x.setWidth 64)
  have l23 : Live p s base m23 23 := l22.written .x7 _ rfl rfl
  have p23 : m23.regs.get? .x10 = some (record state q i + BitVec.ofNat 64 j) := by
    simp (disch := decide) only [m23,m22,writeAdvanced,finishAt,prepared,read_put,read_put_other]
  have addr : record state q i + BitVec.ofNat 64 j + 8#64 = record state q i + 8#64 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 j),← BitVec.add_assoc]
  have loan : Borrowed q state query (record state q i + BitVec.ofNat 64 j + 8#64) 1 := by
    rw [addr]; exact .byte i j inside small
  have h23 := load_record b l23 p23 loan
  have mem23 : m23.mem = s.mem := inv.mem
  have yval : mappedBytes (p.view m23) (record state q i + 8#64 + BitVec.ofNat 64 j) 1 = y := by
    change (p.view m23).byteAt _ = _
    simpa only [Placement.view,mem23] using right
  rw [addr,yval] at h23
  let m24 := writeAdvanced base 23 m23 .x10 (y.setWidth 64)
  have l24 : Live p s base m24 24 := l23.written .x10 _ rfl rfl
  have xreg : m24.regs.get? .x7 = some (x.setWidth 64) := by
    simp (disch := decide) only [m24,m23,writeAdvanced,finishAt,prepared,read_put,read_put_other]
  have yreg : m24.regs.get? .x10 = some (y.setWidth 64) := read_written_same _ _ _ _ _ (by decide)
  have h24 := test24 b l24 xreg yreg
  have pre := h19.append (h20.append (h21.append (h22.append (h23.append h24))))
  by_cases same : x = y
  · rw [if_neg (fun h => h (congrArg (BitVec.setWidth 64) same))] at pre
    rw [if_pos same]
    refine ⟨_,pre,l24.fallen rfl,⟨⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m24,m23,m22,m21,m20,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.idx,inv.slot,inv.stride,inv.table,inv.cursor,inv.limit,inv.count,inv.data,inv.index,pos]
  · have diff : x.setWidth 64 ≠ y.setWidth 64 := by
      intro h
      have a := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth] at a
      exact same (BitVec.eq_of_toNat_eq (by omega))
    rw [if_pos diff] at pre
    rw [if_neg same]
    refine ⟨_,pre,l24.jumped,⟨⟨inv.mem,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m24,m23,m22,m21,m20,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.idx,inv.slot,inv.stride,inv.table,inv.cursor,inv.limit,inv.count,inv.data,inv.index,pos]

end Libp2p.IdxFind.RISCV64
