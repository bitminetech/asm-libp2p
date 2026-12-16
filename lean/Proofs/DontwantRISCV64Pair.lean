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

def pairTrace (b l r : Address) :=
  [event b 19,event b 20,event b 21,event b 22 (some (l,1)),event b 23 (some (r,1)),event b 24]

theorem readPair {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} {i j : Nat} {x y : BitVec 8} (b : Boundary p s base state query out stop q)
    (live : Live p s base t 19) (inv : Saved s t state query out q i)
    (pos : t.regs.get? .x6 = some (BitVec.ofNat 64 j))
    (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : (p.view s).byteAt (proposal query q + BitVec.ofNat 64 j) = x)
    (right : (p.view s).byteAt (record state q i + 16#64 + BitVec.ofNat 64 j) = y) :
    ∃ u, Prefix p base stop state query out q t
      (pairTrace base (proposal query q + BitVec.ofNat 64 j) (record state q i + 16#64 + BitVec.ofNat 64 j)) u ∧
      Live p s base u (if x = y then 25 else 27) ∧ Saved s u state query out q i ∧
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
  have addr : record state q i + BitVec.ofNat 64 j + 16#64 = record state q i + 16#64 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 j),← BitVec.add_assoc]
  have loan : Borrowed q state query out (record state q i + BitVec.ofNat 64 j + 16#64) 1 := by
    rw [addr]; exact .byte i j inside small
  have h23 := load_record b l23 p23 loan
  have mem23 : m23.mem = s.mem := inv.mem
  have yval : mappedBytes (p.view m23) (record state q i + 16#64 + BitVec.ofNat 64 j) 1 = y := by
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
    refine ⟨_,pre,l24.fallen rfl,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m24,m23,m22,m21,m20,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor,pos]
  · have diff : x.setWidth 64 ≠ y.setWidth 64 := by
      intro h
      have a := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth] at a
      exact same (BitVec.eq_of_toNat_eq (by omega))
    rw [if_pos diff] at pre
    rw [if_neg same]
    refine ⟨_,pre,l24.jumped,⟨inv.mem,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m24,m23,m22,m21,m20,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,
      read_put_other,inv.outAt,inv.slot,inv.ttl,inv.now,inv.count,inv.data,inv.cursor,pos]

end Libp2p.Dontwant.RISCV64
