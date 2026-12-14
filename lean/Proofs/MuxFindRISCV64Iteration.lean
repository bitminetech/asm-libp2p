import Proofs.MuxFindRISCV64Setup
import Proofs.ShellAddressRISCV64Operands
namespace Libp2p.MuxFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

open Libp2p.ShellAddress.RISCV64 (aligned_at)



structure Candidate (s t : Machine) (state out : Address) (q : Request) (e : Entry) : Prop
    extends Saved s t state out q where
  result : t.regs.get? .x6 = some (location q e)
  address : t.regs.get? .x7 = some (record state q e)

def idTrace (b ptr : Address) : List Observation :=
  [event b 6,event b 7,event b 8,event b 9,event b 10 (some (ptr+16,8)),event b 11]
def sideTrace (b ptr : Address) : List Observation :=
  [event b 12 (some (ptr+24,8)),event b 13,event b 14]
def nextTrace (b ptr : Address) : List Observation :=
  [event b 15 (some (ptr+112,8)),event b 16]

theorem getID {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {e : Entry} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 6) (inv : Saved s t state out q)
    (inside : e ∈ q.chain) (cur : t.regs.get? .x14 = some (BitVec.ofNat 64 e.index))
    (data : mappedBytes (p.view s) (record state q e + 16#64) 8 = e.id) :
    ∃ u, Prefix p base stop state query out q t (idTrace base (record state q e)) u ∧
      Live p s base u (if e.id = q.id then 12 else 15) ∧ Candidate s u state out q e := by
  have h6 := test6 b live cur inv.none
  rw [if_neg (present b.valid inside)] at h6
  let m7 := fallthrough base 6 t
  have l7 : Live p s base m7 7 := live.fallen rfl
  have idx : m7.regs.get? .x14 = some (BitVec.ofNat 64 e.index) :=
    (reg_fallen base 6 t _ (by decide) (by decide)).trans cur
  have stride : m7.regs.get? .x17 = some 368#64 :=
    (reg_fallen base 6 t _ (by decide) (by decide)).trans inv.stride
  have h7 := op7 b l7 idx stride
  let m8 := writeAdvanced base 7 m7 .x6 (BitVec.ofNat 64 e.index * 368#64)
  have l8 : Live p s base m8 8 := l7.written .x6 _ rfl rfl
  have prod : m8.regs.get? .x6 = some (BitVec.ofNat 64 e.index * 368#64) :=
    read_written_same _ _ _ _ _ (by decide)
  have table : m8.regs.get? .x13 = some (BitVec.ofNat 64 q.table) := by
    simp (disch := decide) only [m8,m7,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,inv.table]
  have h8 := op8 b l8 prod table
  rw [location_eq_rev q e] at h8
  let m9 := writeAdvanced base 8 m8 .x6 (location q e)
  have l9 : Live p s base m9 9 := l8.written .x6 _ rfl rfl
  have loc : m9.regs.get? .x6 = some (location q e) := read_written_same _ _ _ _ _ (by decide)
  have st : m9.regs.get? .x10 = some state := by
    simp (disch := decide) only [m9,m8,m7,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,inv.stateAt]
  have h9 := op9 b l9 st loc
  let m10 := writeAdvanced base 9 m9 .x7 (record state q e)
  have l10 : Live p s base m10 10 := l9.written .x7 _ rfl rfl
  have ptr : m10.regs.get? .x7 = some (record state q e) := read_written_same _ _ _ _ _ (by decide)
  have h10 := field_prefix b l10.stable l10.image 10 l10.pc
    (ptr := record state q e) (address := record state q e + 16#64)
    (.Regidx 28) (.Regidx 7) 16 rfl rfl
    (loan := .stream e inside 16 (by decide))
    (recordAligned b inside 16 (by decide) (by decide))
    (fun u regs => reg7 u _ (prep_read ptr regs (by decide))) .x28 rfl (by decide) put28
  have mem : m10.mem = s.mem := inv.mem
  have value : mappedBytes (p.view m10) (record state q e + 16#64) 8 = e.id := by
    simpa only [Placement.view,mem] using data
  rw [value,observe10 _ _ _ ptr] at h10
  let m11 := writeAdvanced base 10 m10 .x28 (e.id)
  have l11 : Live p s base m11 11 := l10.written .x28 _ rfl rfl

  have id : m11.regs.get? .x28 = some e.id := read_written_same _ _ _ _ _ (by decide)
  have key : m11.regs.get? .x15 = some q.id := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.id]
  have h11 := test11 b l11 id key
  have pre := h6.append (h7.append (h8.append (h9.append (h10.append h11))))
  by_cases same : e.id = q.id
  · rw [if_pos same]
    rw [if_neg (fun h => h same)] at pre
    refine ⟨_,pre,l11.fallen rfl,⟨⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m11,m10,m9,m8,m7,fallthrough,jumpAdvanced,writeAdvanced,
      finishAt,prepared,read_put,read_put_other,inv.stateAt,inv.outAt,inv.table,inv.id,inv.side,inv.stride,inv.none]
  · rw [if_neg same]
    rw [if_pos same] at pre
    refine ⟨_,pre,l11.jumped,⟨⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m11,m10,m9,m8,m7,fallthrough,jumpAdvanced,writeAdvanced,
      finishAt,prepared,read_put,read_put_other,inv.stateAt,inv.outAt,inv.table,inv.id,inv.side,inv.stride,inv.none]

theorem getSide {p : Placement} {s m12 : Machine} {base state query out stop : Address}
    {q : Request} {e : Entry} (b : Boundary p s base state query out stop q)
    (l12 : Live p s base m12 12) (inv : Candidate s m12 state out q e)
    (inside : e ∈ q.chain)
    (data : mappedBytes (p.view s) (record state q e + 24#64) 8 = e.flags) :
    ∃ u, Prefix p base stop state query out q m12 (sideTrace base (record state q e)) u ∧
      Live p s base u (if (e.flags &&& 1#64) = q.side then 18 else 15) ∧ Candidate s u state out q e := by
  have h12 := field_prefix b l12.stable l12.image 12 l12.pc
    (ptr := record state q e) (address := record state q e + 24#64)
    (.Regidx 28) (.Regidx 7) 24 rfl rfl
    (loan := .stream e inside 24 (by decide))
    (recordAligned b inside 24 (by decide) (by decide))
    (fun u regs => reg7 u _ (prep_read inv.address regs (by decide))) .x28 rfl (by decide) put28
  have mem : m12.mem = s.mem := inv.mem
  have value : mappedBytes (p.view m12) (record state q e + 24#64) 8 = e.flags := by
    simpa only [Placement.view,mem] using data
  rw [value,observe12 _ _ _ inv.address] at h12
  let m13 := writeAdvanced base 12 m12 .x28 (e.flags)
  have l13 : Live p s base m13 13 := l12.written .x28 _ rfl rfl

  have flags : m13.regs.get? .x28 = some e.flags := read_written_same _ _ _ _ _ (by decide)
  have h13 := op13 b l13 flags
  let m14 := writeAdvanced base 13 m13 .x28 (e.flags &&& 1#64)
  have l14 : Live p s base m14 14 := l13.written .x28 _ rfl rfl
  have bit : m14.regs.get? .x28 = some (e.flags &&& 1#64) := read_written_same _ _ _ _ _ (by decide)
  have side : m14.regs.get? .x16 = some q.side := by
    simp (disch := decide) only [m14,m13,writeAdvanced,finishAt,prepared,read_put_other,inv.side]
  have h14 := test14 b l14 bit side
  have pre := h12.append (h13.append h14)
  by_cases hit : (e.flags &&& 1#64) = q.side
  · rw [if_pos hit] at pre ⊢
    refine ⟨_,pre,l14.jumped,⟨⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m14,m13,inv.result,inv.address,fallthrough,jumpAdvanced,writeAdvanced,
      finishAt,prepared,read_put,read_put_other,inv.stateAt,inv.outAt,inv.table,inv.id,inv.side,inv.stride,inv.none]
  · rw [if_neg hit] at pre ⊢
    refine ⟨_,pre,l14.fallen rfl,⟨⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m14,m13,inv.result,inv.address,fallthrough,jumpAdvanced,writeAdvanced,
      finishAt,prepared,read_put,read_put_other,inv.stateAt,inv.outAt,inv.table,inv.id,inv.side,inv.stride,inv.none]

theorem getNext {p : Placement} {s m15 : Machine} {base state query out stop : Address}
    {q : Request} {e : Entry} {es : List Entry} (b : Boundary p s base state query out stop q)
    (l15 : Live p s base m15 15) (inv : Candidate s m15 state out q e)
    (inside : e ∈ q.chain)
    (data : mappedBytes (p.view s) (record state q e + 112#64) 8 = headIndex es) :
    ∃ u, Prefix p base stop state query out q m15 (nextTrace base (record state q e)) u ∧
      Live p s base u 6 ∧ Saved s u state out q ∧ u.regs.get? .x14 = some (headIndex es) := by
  have h15 := field_prefix b l15.stable l15.image 15 l15.pc
    (ptr := record state q e) (address := record state q e + 112#64)
    (.Regidx 14) (.Regidx 7) 112 rfl rfl
    (loan := .stream e inside 112 (by decide))
    (recordAligned b inside 112 (by decide) (by decide))
    (fun u regs => reg7 u _ (prep_read inv.address regs (by decide))) .x14 rfl (by decide) put14
  have mem : m15.mem = s.mem := inv.mem
  have value : mappedBytes (p.view m15) (record state q e + 112#64) 8 = headIndex es := by
    simpa only [Placement.view,mem] using data
  rw [value,observe15 _ _ _ inv.address] at h15
  let m16 := writeAdvanced base 15 m15 .x14 (headIndex es)
  have l16 : Live p s base m16 16 := l15.written .x14 _ rfl rfl

  have h16 := back b l16
  refine ⟨_,h15.append h16,l16.jumped,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (disch := decide) only [m16,fallthrough,jumpAdvanced,writeAdvanced,
      finishAt,prepared,read_put,read_put_other,inv.stateAt,inv.outAt,inv.table,inv.id,inv.side,inv.stride,inv.none]

end Libp2p.MuxFind.RISCV64
