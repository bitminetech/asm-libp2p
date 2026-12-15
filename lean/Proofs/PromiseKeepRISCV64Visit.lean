import Proofs.PromiseKeepRISCV64Finish

namespace Libp2p.PromiseKeep.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 9500000

theorem visit {p : Placement} {s t m : Machine} {base state query stop row : Address}
    {q : Request} {n : Nat} (b : Boundary p s base state query stop q) {e : Entry} {idx : Nat}
    (u : Unseen p s m state query idx) (atRow : row = record query idx)
    (lt : idx < capacity) (bound : n+1 ≤ capacity)
    (live : Live p s base t 3) (inv : Invariant q m t state row (n+1))
    (value : mappedBytes (p.view s) row 8 = e.peer)
    (length : mappedBytes (p.view s) (row+16) 8 = e.length)
    (data : ∀ j < q.count, mappedBytes (p.view s) (row + BitVec.ofNat 64 j + 24) 1 = e.data j) :
    let tag := classify q e
    ∃ f, Prefix p base stop state query q t (visitTrace base state row q.count tag) f ∧ Live p s base f 3 ∧
      Invariant q (if tag = .checked true then store p m row free else m) f state (row+56) n := by
  have inside : InTable query row := ⟨idx,lt,atRow⟩
  have h3 := test3 b live inv.count
  rw [if_neg (remaining bound)] at h3
  let m4 := fallthrough base 3 t
  have l4 : Live p s base m4 4 := live.fallen rfl
  have ptr4 : m4.regs.get? .x11 = some row := by simp (disch := decide) only [m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]
  have loan : Borrowed q state query row 8 := .row row inside
  have h4 := field_prefix b l4.stable l4.image 4 l4.pc
    (ptr := row) (address := row) (.Regidx 15) (.Regidx 11) 0 rfl (BitVec.add_zero _)
    loan (b.aligned _ loan) (fun w regs => reg11 w _ (prep_read ptr4 regs (by decide)))
    .x15 rfl (by decide) put15
  have rowValue : mappedBytes (p.view m4) row 8 = e.peer := by
    rw [view_eq (show m4.mem = m.mem from inv.same),u]
    · exact value
    · exact fun j hj => .inr ⟨idx,Nat.le_refl _,lt,j,by omega,by rw [atRow]⟩
  rw [rowValue,observe4 _ _ _ ptr4] at h4
  let m5 := writeAdvanced base 4 m4 .x15 e.peer
  have l5 : Live p s base m5 5 := l4.written .x15 _ rfl rfl
  have h5 := test5 b l5 (x := e.peer) (y := free)
    (by simp (disch := decide) only [m5,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]) (by simp (disch := decide) only [m5,m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel])
  by_cases active : e.peer = free
  · rw [if_pos active] at h5
    let m6 := jumpAdvanced base 5 m5 (sitePC base 21)
    have a : Invariant q m m6 state row (n+1) := by constructor <;> simp (disch := decide) only [m6,m5,m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel] <;> first | rfl | exact inv.same
    obtain ⟨f,run,alive,after⟩ := advance b l5.jumped a
    simp only [classify,active,↓reduceIte]
    exact ⟨f,fun _ _ final => (h3 _ _ (h4 _ _ (h5 _ _ (run _ _ final)))),alive,after⟩
  rw [if_neg active] at h5
  let m6 := fallthrough base 5 m5
  have l6 : Live p s base m6 6 := l5.fallen rfl
  have ptr6 : m6.regs.get? .x11 = some row := by simp (disch := decide) only [m6,m5,m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]
  have lenLoan : Borrowed q state query (row+16) 8 := .length row inside
  have h6 := field_prefix b l6.stable l6.image 6 l6.pc
    (ptr := row) (address := row+16) (.Regidx 15) (.Regidx 11) 16 rfl rfl
    lenLoan (b.aligned _ lenLoan) (fun w regs => reg11 w _ (prep_read ptr6 regs (by decide)))
    .x15 rfl (by decide) put15
  have lenValue : mappedBytes (p.view m6) (row+16) 8 = e.length := by
    rw [view_eq (show m6.mem = m.mem from inv.same),u]
    · exact length
    · exact fun j hj => .inr ⟨idx,Nat.le_refl _,lt,16+j,by omega,by simp [atRow,BitVec.ofNat_add,BitVec.add_assoc]⟩
  rw [lenValue,observe6 _ _ _ ptr6] at h6
  let m7 := writeAdvanced base 6 m6 .x15 e.length
  have l7 : Live p s base m7 7 := l6.written .x15 _ rfl rfl
  have h7 := test7 b l7 (x := e.length) (y := size q)
    (by simp (disch := decide) only [m7,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel]) (by simp (disch := decide) only [m7,m6,m5,m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel])
  by_cases len : e.length ≠ size q
  · rw [if_pos len] at h7
    let m8 := jumpAdvanced base 7 m7 (sitePC base 21)
    have a : Invariant q m m8 state row (n+1) := by constructor <;> simp (disch := decide) only [m8,m7,m6,m5,m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel] <;> first | rfl | exact inv.same
    obtain ⟨f,run,alive,after⟩ := advance b l7.jumped a
    simp only [classify,active,len,↓reduceIte]
    exact ⟨f,fun _ _ final => (h3 _ _ (h4 _ _ (h5 _ _ (h6 _ _ (h7 _ _ (run _ _ final)))))),alive,after⟩
  rw [if_neg len] at h7
  let m8 := fallthrough base 7 m7
  have l8 : Live p s base m8 8 := l7.fallen rfl
  have h8 := constant_prefix b l8.stable l8.image 8 l8.pc (.Regidx 15) .x15
    (by decide) rfl 0 rfl put15
  rw [observe_quiet _ _ _ (by decide)] at h8
  let m9 := writeAdvanced base 8 m8 .x15 0#64
  have l9 : Live p s base m9 9 := l8.written .x15 _ rfl rfl
  have h9 := constant_prefix b l9.stable l9.image 9 l9.pc (.Regidx 16) .x16
    (by decide) rfl 0 rfl put16
  rw [observe_quiet _ _ _ (by decide)] at h9
  let m10 := writeAdvanced base 9 m9 .x16 0#64
  have l10 : Live p s base m10 10 := l9.written .x16 _ rfl rfl
  have a : Invariant q m m10 state row (n+1) := by constructor <;> simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel] <;> first | rfl | exact inv.same
  obtain ⟨mid,body,alive,pre,acc⟩ := compareID b u atRow lt data l10 a (i := 0)
    (by simp (disch := decide) only [m10,m9,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel] <;> rfl) (by simp (disch := decide) only [m10,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,read_put_other,read_put,inv.input,inv.ptr,inv.len,inv.count,inv.sentinel] <;> rfl)
    q.count (Nat.zero_add _)
  obtain ⟨f,finish,last,after⟩ := finishID b inside alive pre acc
  have same : e.length = size q := by simpa using len
  simp only [classify,active,same,↓reduceIte,visitTrace,List.append_assoc]
  exact ⟨f,fun _ _ final => (h3 _ _ (h4 _ _ (h5 _ _ (h6 _ _ (h7 _ _ (h8 _ _ (h9 _ _ ((body.append finish) _ _ final)))))))),last,after⟩

end Libp2p.PromiseKeep.RISCV64
