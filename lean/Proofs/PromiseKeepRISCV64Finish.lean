import Proofs.PromiseKeepRISCV64Bytes

namespace Libp2p.PromiseKeep.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 9500000

theorem advance {p : Placement} {s t m : Machine} {base state query stop row : Address}
    {q : Request} {n : Nat} (b : Boundary p s base state query stop q)
    (live : Live p s base t 21) (inv : Invariant q m t state row (n+1)) :
    ∃ f, Prefix p base stop state query q t [event base 21, event base 22, event base 23] f ∧ Live p s base f 3 ∧
      Invariant q m f state (row+56) n := by
  have h21 := op21 b live inv.ptr
  let m22 := writeAdvanced base 21 t .x11 (row + 56#64)
  have l22 : Live p s base m22 22 := live.written .x11 _ rfl rfl
  have h22 := op22 b l22 (x := BitVec.ofNat 64 (n+1)) (by simp (disch := decide) only [m22,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel])
  have dec : BitVec.ofNat 64 (n+1) + (-1#64) = BitVec.ofNat 64 n :=
    (BitVec.sub_eq_add_neg _ _).symm.trans (decrease _)
  rw [dec] at h22
  let m23 := writeAdvanced base 22 m22 .x13 (BitVec.ofNat 64 n)
  have l23 : Live p s base m23 23 := l22.written .x13 _ rfl rfl
  have h23 := back23 b l23
  let m24 := jumpAdvanced base 23 m23 (sitePC base 3)
  refine ⟨m24,?_,l23.jumped,?_⟩
  · exact fun _ _ final => (h21 _ _ (h22 _ _ (h23 _ _ final)))
  · constructor <;> simp (disch := decide) only [m24,m23,m22,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel] <;> first | rfl | exact inv.same

theorem finishID {p : Placement} {s t m : Machine} {base state query stop row : Address}
    {q : Request} {n : Nat} (b : Boundary p s base state query stop q) {e : Entry}
    (inside : InTable query row) (live : Live p s base t 19) (inv : Invariant q m t state row (n+1))
    (acc : t.regs.get? .x16 = some (delta q e q.count)) :
    let hit := sameID q e
    ∃ f, Prefix p base stop state query q t (finishTrace base row hit) f ∧ Live p s base f 3 ∧
      Invariant q (if Tag.checked hit = .checked true then store p m row free else m) f state (row+56) n := by
  have h19 := test19 b live acc
  dsimp only
  cases test : sameID q e with
  | false =>
    have diff : delta q e q.count ≠ 0#64 := fun h =>
      Bool.false_ne_true (test.symm.trans ((matches_iff q e).mpr h))
    rw [if_pos diff] at h19
    let m21 := jumpAdvanced base 19 t (sitePC base 21)
    have a : Invariant q m m21 state row (n+1) := by constructor <;> simp (disch := decide) only [m21,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel] <;> first | rfl | exact inv.same
    obtain ⟨f,run,alive,after⟩ := advance b live.jumped a
    exact ⟨f,h19.append run,alive,after⟩
  | true =>
    have eq := (matches_iff q e).mp test
    rw [if_neg (fun ne => ne eq)] at h19
    let m20 := fallthrough base 19 t
    have l20 : Live p s base m20 20 := live.fallen rfl
    have ptr : m20.regs.get? .x11 = some row := by simp (disch := decide) only [m20,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]
    have freeWord : m20.regs.get? .x14 = some free := by simp (disch := decide) only [m20,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]
    have h20 := store_prefix (ptr := row) (word := free) b inside (d := 0) (by decide)
      (by decide) 20 l20 (.Regidx 14) (.Regidx 11) 0 rfl rfl
      (fun w regs => reg11 w _ (prep_read ptr regs (by decide)))
      (fun w regs => reg14 w _ (prep_read freeWord regs (by decide)))
    rw [observe20 _ _ _ ptr] at h20
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h20
    let m21 := stored 20 base (p.physical row) free m20
    have l21 : Live p s base m21 21 := by
      simpa [m21] using l20.stored_next (j := 21) b inside (d := 0) (by decide) (by decide) free rfl
    have a : Invariant q (store p m row free) m21 state row (n+1) := by
      constructor
      all_goals first
        | exact stored_memory (p := p) 20 base row free (show m20.mem = m.mem from inv.same)
        | simp (disch := decide) only [m21,m20,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel,stored,patch_regs]
    obtain ⟨f,run,alive,after⟩ := advance b l21 a
    exact ⟨f,(h19.append h20).append run,alive,after⟩

end Libp2p.PromiseKeep.RISCV64
