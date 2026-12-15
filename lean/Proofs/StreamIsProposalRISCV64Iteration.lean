import Proofs.StreamIsProposalRISCV64Setup
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.StreamIsProposal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)



def testTrace (b p : Address) :=
  [event b 8 (some (p,8)), event b 9]

theorem testEntry {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 8) (inv : Saved s t state query out q) :
    ∃ u, Prefix p base stop state query out q t (testTrace base state) u ∧
      Live p s base u (if q.entry.length = q.count then 10 else 19) ∧ Saved s u state query out q := by
  have field := b.data.1
  let m11 := t
  have l11 := live
  have ptr := inv.cursor
  have h11 := field_prefix b l11.stable l11.image 8 l11.pc
    (ptr := state) (address := state) (.Regidx 5) (.Regidx 13) 0 rfl (BitVec.add_zero _)
    (.length) (b.stateAligned)
    (fun u regs => reg13 u _ (prep_read ptr regs (by decide))) .x5 rfl (by decide) put5
  have mem : m11.mem = s.mem := inv.mem
  have value : mappedBytes (p.view m11) (state) 8 = BitVec.ofNat 64 q.entry.length := by
    simpa only [Placement.view, mem] using field
  rw [value,observe8 _ _ _ ptr] at h11
  let m12 := writeAdvanced base 8 m11 .x5 (BitVec.ofNat 64 q.entry.length)
  have l12 : Live p s base m12 9 := l11.written .x5 _ rfl rfl
  have len : m12.regs.get? .x5 = some (BitVec.ofNat 64 q.entry.length) := read_written_same _ _ _ _ _ (by decide)
  have count : m12.regs.get? .x15 = some (BitVec.ofNat 64 q.count) := by
    simp (disch := decide) only [m12,m11,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,inv.count]
  have h12 := test9 b l12 len count
  have eq := eq_word (i := q.entry.length) (j := q.count)
    (by have := length_bound b.valid; omega) (by have := count_bound b.valid; omega)
  have pre := h11.append h12
  by_cases same : q.entry.length = q.count
  · rw [if_neg (fun h => h (eq.mpr same))] at pre
    rw [if_pos same]
    refine ⟨_,pre,l12.fallen rfl,⟨inv.mem,?_,?_,?_,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m12,m11,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.cursor,inv.count,inv.data,inv.flag]
  · rw [if_pos (mt eq.mp same)] at pre
    rw [if_neg same]
    refine ⟨_,pre,l12.jumped,⟨inv.mem,?_,?_,?_,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m12,m11,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.cursor,inv.count,inv.data,inv.flag]

def pairTrace (b l r : Address) :=
  [event b 11,event b 12,event b 13,event b 14 (some (l,1)),event b 15 (some (r,1)),event b 16]

theorem readPair {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {j : Nat} {x y : BitVec 8} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 11) (inv : Saved s t state query out q)
    (pos : t.regs.get? .x6 = some (BitVec.ofNat 64 j))
    (bound : j < q.count) (small : j < q.entry.length)
    (left : (p.view s).byteAt (proposal query q + BitVec.ofNat 64 j) = x)
    (right : (p.view s).byteAt (state + 8#64 + BitVec.ofNat 64 j) = y) :
    ∃ u, Prefix p base stop state query out q t
      (pairTrace base (proposal query q + BitVec.ofNat 64 j) (state + 8#64 + BitVec.ofNat 64 j)) u ∧
      Live p s base u (if x = y then 17 else 19) ∧ Saved s u state query out q ∧
      u.regs.get? .x6 = some (BitVec.ofNat 64 j) := by
  have h14 := test11 b live pos inv.count
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound b.valid; omega) (by have := count_bound b.valid; omega)).mp (by omega)
  rw [if_neg ne] at h14
  let m15 := fallthrough base 11 t
  have l15 : Live p s base m15 12 := live.fallen rfl
  have p15 : m15.regs.get? .x6 = some (BitVec.ofNat 64 j) :=
    (reg_fallen base 11 t _ (by decide) (by decide)).trans pos
  have d15 : m15.regs.get? .x16 = some (proposal query q) :=
    (reg_fallen base 11 t _ (by decide) (by decide)).trans inv.data
  have h15 := op12 b l15 d15 p15
  let m16 := writeAdvanced base 12 m15 .x7 (proposal query q + BitVec.ofNat 64 j)
  have l16 : Live p s base m16 13 := l15.written .x7 _ rfl rfl
  have p16 : m16.regs.get? .x6 = some (BitVec.ofNat 64 j) := by
    simp (disch := decide) only [m16,writeAdvanced,finishAt,prepared,read_put_other,p15]
  have d16 : m16.regs.get? .x13 = some (state) := by
    simp (disch := decide) only [m16,m15,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,inv.cursor]
  have h16 := op13 b l16 d16 p16
  let m17 := writeAdvanced base 13 m16 .x28 (state + BitVec.ofNat 64 j)
  have l17 : Live p s base m17 14 := l16.written .x28 _ rfl rfl
  have p17 : m17.regs.get? .x7 = some (proposal query q + BitVec.ofNat 64 j) := by
    simp (disch := decide) only [m17,m16,writeAdvanced,finishAt,prepared,read_put,read_put_other]
  have h17 := load_query b l17 p17 (.input j bound)
  have mem17 : m17.mem = s.mem := inv.mem
  have xval : mappedBytes (p.view m17) (proposal query q + BitVec.ofNat 64 j) 1 = x := by
    change (p.view m17).byteAt _ = _
    simpa only [Placement.view, mem17] using left
  rw [xval] at h17
  let m18 := writeAdvanced base 14 m17 .x7 (x.setWidth 64)
  have l18 : Live p s base m18 15 := l17.written .x7 _ rfl rfl
  have p18 : m18.regs.get? .x28 = some (state + BitVec.ofNat 64 j) := by
    simp (disch := decide) only [m18,m17,writeAdvanced,finishAt,prepared,read_put,read_put_other]
  have addr : state + BitVec.ofNat 64 j + 8#64 = state + 8#64 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 j),← BitVec.add_assoc]
  have loan : Borrowed q state query (state + BitVec.ofNat 64 j + 8#64) 1 := by
    rw [addr]; exact .byte j small
  have h18 := load_record b l18 p18 loan
  have mem18 : m18.mem = s.mem := inv.mem
  have yval : mappedBytes (p.view m18) (state + 8#64 + BitVec.ofNat 64 j) 1 = y := by
    change (p.view m18).byteAt _ = _
    simpa only [Placement.view,mem18] using right
  rw [addr,yval] at h18
  let m19 := writeAdvanced base 15 m18 .x28 (y.setWidth 64)
  have l19 : Live p s base m19 16 := l18.written .x28 _ rfl rfl
  have xreg : m19.regs.get? .x7 = some (x.setWidth 64) := by
    simp (disch := decide) only [m19,m18,writeAdvanced,finishAt,prepared,read_put,read_put_other]
  have yreg : m19.regs.get? .x28 = some (y.setWidth 64) := read_written_same _ _ _ _ _ (by decide)
  have h19 := test16 b l19 xreg yreg
  have pre := h14.append (h15.append (h16.append (h17.append (h18.append h19))))
  by_cases same : x = y
  · rw [if_neg (fun h => h (congrArg (BitVec.setWidth 64) same))] at pre
    rw [if_pos same]
    refine ⟨_,pre,l19.fallen rfl,⟨inv.mem,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m19,m18,m17,m16,m15,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.cursor,inv.count,inv.data,inv.flag,pos]
  · have diff : x.setWidth 64 ≠ y.setWidth 64 := by
      intro h
      have a := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth] at a
      exact same (BitVec.eq_of_toNat_eq (by omega))
    rw [if_pos diff] at pre
    rw [if_neg same]
    refine ⟨_,pre,l19.jumped,⟨inv.mem,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m19,m18,m17,m16,m15,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.cursor,inv.count,inv.data,inv.flag,pos]

end Libp2p.StreamIsProposal.RISCV64
