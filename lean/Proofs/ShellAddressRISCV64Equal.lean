import Requirements.ShellAddressRISCV64Equal
import Proofs.ShellAddressRISCV64Execution

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte applyPeerWrites address_offset region_contains_offset)

private theorem return_pc {base stop : Address} {s t : Machine} {trace : List Observation}
    (run : FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem deterministic {base stop : Address} {s t : Machine} {trace : List Observation}
    (a : FirstReturn base stop s trace t) {u : Machine} {other : List Observation}
    (b : FirstReturn base stop s other u) : u = t ∧ other = trace := by
  induction a generalizing u other with
  | done _ returned =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | next _ notReturned => exact False.elim (notReturned returned)
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases b with
    | done _ returned => exact False.elim (beforeReturn returned)
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      obtain ⟨ret, obs⟩ := ih tail'
      refine ⟨ret, ?_⟩
      rw [obs]
      have offsetPC := Option.some.inj (pc.symm.trans ‹_ = some (base + BitVec.ofNat 64 alternate.offset)›)
      simp only [observe, offsetPC, sameEncoding, List.cons.injEq, and_true]
      have equalScalar : site.scalar = alternate.scalar := by
        have first := scalar_at member
        have second := scalar_at ‹alternate ∈ sites›
        rw [sameEncoding, sameInstr] at first
        generalize alternate.encoding = encoding at first second
        cases encoding with
        | compressed word =>
          exact ExecutionResult.ExecuteAs.inj (Option.some.inj (first.symm.trans second))
        | base word => exact first.symm.trans second
      rw [equalScalar]

private theorem path_bound (base input output length : Address) (kind : PathKind) :
    (publicTrace base input output length kind).length = retiredCount kind := by cases kind <;> rfl

private theorem span_at (base : Address) (size : Nat) (valid : (⟨base, size⟩ : Region).Valid)
    (offset width : Nat) (fits : offset + width ≤ size) :
    Span ⟨base, size⟩ (base + BitVec.ofNat 64 offset) width := by
  intro i within
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < size by omega)


private def nativeNeeded (site : Nat) : Nat :=
  match site with
  | 5 | 18 => 2
  | 8 => 16
  | 9 => 24
  | 21 => 8
  | 26 => 4
  | _ => 0

private def pathExtent : PathKind → Nat
  | .invalidExtent => 0
  | .invalidIPv4 | .ipv4 => 16
  | _ => 28

private theorem nativeFit (kind : PathKind) (site : Nat) (h : site ∈ path kind) :
    nativeNeeded site ≤ pathExtent kind := by
  have checks : (path kind).all (fun i => decide (nativeNeeded i ≤ pathExtent kind)) = true := by
    cases kind <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks site h)

private theorem classifyExtent (layout : ShellSockaddr.Layout) (v : NativeValue) :
    pathExtent (classify layout v) ≤ v.extent.toNat := by
  unfold pathExtent
  by_cases four : hasIPv4Extent v = true
  · have valid : v.extent = 16 := by simpa only [hasIPv4Extent, beq_iff_eq] using four
    rw [valid, classify, if_pos four]
    by_cases selected : validIPv4 layout v = true <;> simp [selected]
  · by_cases six : hasIPv6Extent v = true
    · have valid : v.extent = 28 := by simpa only [hasIPv6Extent, beq_iff_eq] using six
      rw [valid, classify, if_neg four, if_pos six]
      by_cases selected : validIPv6 layout v = true
      · rw [if_pos selected]
        by_cases nz : (v.low != 0) = true
        · rw [if_pos nz]
          decide
        · rw [if_neg nz]
          by_cases mapped : isMapped v = true <;> simp [mapped]
      · rw [if_neg selected]
        decide
    · rw [classify, if_neg four, if_neg six]
      exact Nat.zero_le _

set_option maxHeartbeats 6000000 in
private theorem data_address {p : Placement} {s : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) {event : Observation}
    (listed : event ∈ publicTrace base input output length (classify .linux (value p s input length)))
    {access : Address × Nat} (seen : event.data = some access) :
    DataSpan (nativeExtent p s length) input output length access := by
  obtain ⟨site, member, rfl⟩ := List.mem_map.mp listed
  have fit : nativeNeeded site ≤ nativeExtent p s length :=
    Nat.le_trans (nativeFit _ site member) (classifyExtent .linux (value p s input length))
  have bound : site < 40 := by
    have h : ∀ kind, (path kind).all (· < 40) = true := by intro kind; cases kind <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp (h _) site member)
  have choices : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨ site = 5 ∨ site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 ∨ site = 10 ∨ site = 11 ∨ site = 12 ∨ site = 13 ∨ site = 14 ∨ site = 15 ∨ site = 16 ∨ site = 17 ∨ site = 18 ∨ site = 19 ∨ site = 20 ∨ site = 21 ∨ site = 22 ∨ site = 23 ∨ site = 24 ∨ site = 25 ∨ site = 26 ∨ site = 27 ∨ site = 28 ∨ site = 29 ∨ site = 30 ∨ site = 31 ∨ site = 32 ∨ site = 33 ∨ site = 34 ∨ site = 35 ∨ site = 36 ∨ site = 37 ∨ site = 38 ∨ site = 39 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [publicEvent, Option.some.injEq, reduceCtorEq] at seen <;> subst access
  · exact Or.inr (Or.inr (span_at length 4 b.lengthValid 0 4 (by decide)))
  · exact Or.inl (span_at input _ b.inputValid 0 2 fit)
  · exact Or.inl (span_at input _ b.inputValid 8 8 fit)
  · exact Or.inl (span_at input _ b.inputValid 16 8 fit)
  · exact Or.inl (span_at input _ b.inputValid 0 2 fit)
  · exact Or.inl (span_at input _ b.inputValid 4 4 fit)
  · exact Or.inl (span_at input _ b.inputValid 2 2 fit)
  · exact Or.inr (Or.inl (span_at output 32 b.outputValid 0 8 (by decide)))
  · exact Or.inr (Or.inl (span_at output 32 b.outputValid 8 8 (by decide)))
  · exact Or.inr (Or.inl (span_at output 32 b.outputValid 16 8 (by decide)))
  · exact Or.inr (Or.inl (span_at output 32 b.outputValid 24 8 (by decide)))

private theorem peers_outside (s : Machine) (a : Address) (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, a ≠ w.1) :
    (applyPeerWrites s writes).mem[a.toNat]? = s.mem[a.toNat]? := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyPeerWrites (patchByte s w.1 w.2) rest).mem[a.toNat]? = s.mem[a.toNat]?
    rw [ih _ (fun k member => apart k (by simp [member]))]
    have other : a.toNat ≠ w.1.toNat := fun eq => apart w (by simp) (BitVec.eq_of_toNat_eq eq)
    simp [patchByte, Std.ExtHashMap.getElem?_insert, Ne.symm other]

theorem retires_schedule : ConcurrencyClaim := by
  intro p s base input output length stop entry slots size safe
  obtain ⟨serial, run, _, _, status, memory⟩ := invoke entry.boundary entry.loaded
  refine ⟨serial, run.serial, run.schedule slots size safe, ?_, ?_, ?_⟩
  · simpa only [applyPeerWrites_regs] using return_pc run.serial
  · simpa only [applyPeerWrites_regs] using status
  · intro a owned
    rw [peers_outside serial a slots.flatten, memory]
    intro w member eq
    exact (safe w member).2 (.inr (.inr (.inl (eq ▸ owned))))

namespace Linux

theorem equal : Equal requirements := by
  constructor
  · intro p s base input output length stop entry
    obtain ⟨final, run, _, _, status, memory⟩ := invoke entry.boundary entry.loaded
    exact ⟨final, run.serial, status, memory⟩
  · intro p s base input output length stop entry
    obtain ⟨final, run, stable, _, _, _⟩ := invoke entry.boundary entry.loaded
    exact ⟨final, run.serial, return_pc run.serial, stable.1.registers⟩
  · intro p s base input output length stop entry
    obtain ⟨final, run, stable, frame, _, _⟩ := invoke entry.boundary entry.loaded
    exact ⟨final, run.serial, frame, stable.2, fun _ member _ seen => data_address entry.boundary member seen⟩
  · intro p s base input output length stop entry
    obtain ⟨final, run, _, _, _, _⟩ := invoke entry.boundary entry.loaded
    exact ⟨final, run.serial, return_pc run.serial, path_bound _ _ _ _ _, fun _ _ => deterministic run.serial⟩
  · exact retires_schedule
  · intro p q s t base input output length stop first second selector
    obtain ⟨sf, left, _, _, _, _⟩ := invoke first.boundary first.loaded
    obtain ⟨tf, right, _, _, _, _⟩ := invoke second.boundary second.loaded
    exact ⟨sf, tf, left.serial, right.serial, congrArg _ selector⟩
  · intro p s base input output length stop entry
    obtain ⟨final, run, stable, _, status, memory⟩ := invoke entry.boundary entry.loaded
    exact ⟨final, run.serial, status, memory, stable.1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base input output length stop entry
    obtain ⟨final, run, _, _, _, _⟩ := invoke entry.boundary entry.loaded
    exact ⟨final, run.serial, path_bound _ _ _ _ _⟩
  · intro p s base input output length stop entry
    obtain ⟨final, run, stable, _, _, _⟩ := invoke entry.boundary entry.loaded
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

end Linux
end Libp2p.ShellAddress.RISCV64

#print axioms Libp2p.ShellAddress.RISCV64.Linux.equal
