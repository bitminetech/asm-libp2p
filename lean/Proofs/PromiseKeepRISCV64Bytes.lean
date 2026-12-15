import Proofs.PromiseKeepRISCV64Memory

namespace Libp2p.PromiseKeep.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 9500000

theorem compareID {p : Placement} {s t m : Machine} {base state query stop row : Address}
    {q : Request} {n : Nat} (b : Boundary p s base state query stop q)
    {idx i : Nat} {e : Entry} (u : Unseen p s m state query idx)
    (atRow : row = record query idx) (lt : idx < capacity)
    (data : ∀ j < q.count, mappedBytes (p.view s) (row + BitVec.ofNat 64 j + 24) 1 = e.data j)
    (live : Live p s base t 10) (inv : Invariant q m t state row n)
    (pos : t.regs.get? .x15 = some (BitVec.ofNat 64 i))
    (acc : t.regs.get? .x16 = some (delta q e i))
    (left : Nat) (total : i + left = q.count) :
    ∃ f, Prefix p base stop state query q t (byteTrace base state row i left) f ∧
      Live p s base f 19 ∧ Invariant q m f state row n ∧
      f.regs.get? .x16 = some (delta q e q.count) := by
  induction left generalizing i t with
  | zero =>
    rw [Nat.add_zero] at total
    subst i
    have h10 := test10 b live pos inv.len
    rw [if_pos (show BitVec.ofNat 64 q.count = size q from rfl)] at h10
    let m19 := jumpAdvanced base 10 t (sitePC base 19)
    exact ⟨m19,h10,live.jumped,by constructor <;> simp (disch := decide) only [m19,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel] <;> first | rfl | exact inv.same,by simp (disch := decide) only [m19,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel,acc]⟩
  | succ left ih =>
    have hi : i < q.count := by omega
    have h10 := test10 b live pos inv.len
    rw [if_neg (beforeEnd b.valid hi)] at h10
    let m11 := fallthrough base 10 t
    have l11 : Live p s base m11 11 := live.fallen rfl
    have h11 := op11 b l11 (x := state) (y := BitVec.ofNat 64 i)
      (by simp (disch := decide) only [m11,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]) (by simp (disch := decide) only [m11,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel,pos])
    let m12 := writeAdvanced base 11 m11 .x17 (state + BitVec.ofNat 64 i)
    have l12 : Live p s base m12 12 := l11.written .x17 _ rfl rfl
    have h12 := op12 b l12 (x := row) (y := BitVec.ofNat 64 i)
      (by simp (disch := decide) only [m12,m11,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]) (by simp (disch := decide) only [m12,m11,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel,pos])
    let m13 := writeAdvanced base 12 m12 .x5 (row + BitVec.ofNat 64 i)
    have l13 : Live p s base m13 13 := l12.written .x5 _ rfl rfl
    have h13 := load13 b l13 (address := state + BitVec.ofNat 64 i)
      (by simp (disch := decide) only [m13,m12,m11,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]) (.input i hi)
    have upper := b.valid.2.1
    have lhs : mappedBytes (p.view m13) (state + BitVec.ofNat 64 i + 8#64) 1 = q.data i := by
      rw [view_eq (show m13.mem = m.mem from inv.same),u]
      · exact b.fields.2 i hi
      · exact fun j hj => .inl ⟨i+8+j, by omega, by simp [BitVec.ofNat_add,BitVec.add_assoc]⟩
    rw [lhs] at h13
    let m14 := writeAdvanced base 13 m13 .x17 ((q.data i).setWidth 64)
    have l14 : Live p s base m14 14 := l13.written .x17 _ rfl rfl
    have h14 := load14 b l14 (address := row + BitVec.ofNat 64 i)
      (by simp (disch := decide) only [m14,m13,m12,m11,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]) (.id row ⟨idx,lt,atRow⟩ i hi)
    have rhs : mappedBytes (p.view m14) (row + BitVec.ofNat 64 i + 24#64) 1 = e.data i := by
      rw [view_eq (show m14.mem = m.mem from inv.same),u]
      · exact data i hi
      · exact fun j hj => .inr ⟨idx,Nat.le_refl _,lt,i+24+j,by omega,by simp [atRow,BitVec.ofNat_add,BitVec.add_assoc]⟩
    rw [rhs] at h14
    let m15 := writeAdvanced base 14 m14 .x5 ((e.data i).setWidth 64)
    have l15 : Live p s base m15 15 := l14.written .x5 _ rfl rfl
    have h15 := op15 b l15 (x := (q.data i).setWidth 64) (y := (e.data i).setWidth 64)
      (by simp (disch := decide) only [m15,m14,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]) (by simp (disch := decide) only [m15,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel])
    let m16 := writeAdvanced base 15 m15 .x17 ((q.data i).setWidth 64 ^^^ (e.data i).setWidth 64)
    have l16 : Live p s base m16 16 := l15.written .x17 _ rfl rfl
    have h16 := op16 b l16 (x := delta q e i) (by simp (disch := decide) only [m16,m15,m14,m13,m12,m11,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel,acc])
      (read_written_same _ _ _ _ _ (by decide))
    let m17 := writeAdvanced base 16 m16 .x16 (delta q e (i+1))
    have l17 : Live p s base m17 17 := l16.written .x16 _ rfl rfl
    have h17 := op17 b l17 (x := BitVec.ofNat 64 i) (by simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel,pos])
    rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i+1) by rw [BitVec.ofNat_add]] at h17
    let m18 := writeAdvanced base 17 m17 .x15 (BitVec.ofNat 64 (i+1))
    have l18 : Live p s base m18 18 := l17.written .x15 _ rfl rfl
    have h18 := back18 b l18
    let m19 := jumpAdvanced base 18 m18 (sitePC base 10)
    have after : Invariant q m m19 state row n := by
      constructor <;> simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel] <;> first | rfl | exact inv.same
    obtain ⟨f,run,alive,last,result⟩ := ih (i := i+1) l18.jumped after
      (by change m19.regs.get? .x15 = _; simp (disch := decide) only [m19,m18,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel])
      (by change m19.regs.get? .x16 = _; simp (disch := decide) only [m19,m18,m17,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]) (by omega)
    refine ⟨f,?_,alive,last,result⟩
    intro tail out final
    exact (h10 _ _ (h11 _ _ (h12 _ _ (h13 _ _ (h14 _ _ (h15 _ _ (h16 _ _ (h17 _ _ (h18 _ _ (run _ _ final))))))))))

end Libp2p.PromiseKeep.RISCV64
