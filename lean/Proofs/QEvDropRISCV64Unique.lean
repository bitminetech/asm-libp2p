import Requirements.QEvDropRISCV64Equal
import Proofs.QEvDropRISCV64Finish

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}

theorem siteMember (k : Fin 33) : siteAt k ∈ sites := List.getElem_mem k.isLt


theorem siteOffset_injective {i j : Fin 33} (same : (siteAt i).offset = (siteAt j).offset) : i = j := by
  have sorted : sites.Pairwise (fun a b => a.offset < b.offset) := by decide +kernel
  have slots := List.pairwise_iff_getElem.mp sorted
  apply Fin.eq_of_val_eq
  by_cases h : i.val = j.val
  · exact h
  rcases Nat.lt_or_gt_of_ne h with before | after
  · have offsets := slots i.val j.val (by exact i.isLt) (by exact j.isLt) before
    change (siteAt i).offset < (siteAt j).offset at offsets
    omega
  · have offsets := slots j.val i.val (by exact j.isLt) (by exact i.isLt) after
    change (siteAt j).offset < (siteAt i).offset at offsets
    omega

theorem sitePC_injective {base : Address} {i j : Fin 33} (same : sitePC base i = sitePC base j) : i = j := by
  unfold sitePC at same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  have hi := (site_bounds (siteMember i)).1
  have hj := (site_bounds (siteMember j)).1
  change (siteAt i).offset + 4 ≤ 80 at hi
  change (siteAt j).offset + 4 ≤ 80 at hj
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (siteAt i).offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show (siteAt j).offset < 2^64 by omega)] at eq
  exact siteOffset_injective eq


theorem distinctSites {a : Machine} (e : Entry c p a) (k : Fin 33) (l : Copy.RISCV64.Index) :
    sitePC c.base k ≠ Copy.RISCV64.sitePC (callee c.base) l := by
  intro eq
  exact e.textApart _ (wrapperInside e k) (eq.symm ▸ copyInside e l)

theorem Step.unique {a : Machine} (e : Entry c p a) {x y : Event}
    (left : Step c s t x) (right : Step c s u y) : t = u := by
  cases left with
  | wrapper k f =>
    cases right with
    | wrapper l g =>
      have eq := sitePC_injective (Option.some.inj (f.1.symm.trans g.1))
      subst l
      exact (EStateM.Result.ok.inj (f.2.2.2.symm.trans g.2.2.2)).2
    | copy _ g => exact False.elim (distinctSites e _ _ (Option.some.inj (f.1.symm.trans g.pc)))
  | copy _ f =>
    cases right with
    | wrapper l g => exact False.elim (distinctSites e _ _ (Option.some.inj (g.1.symm.trans f.pc)))
    | copy _ g => exact (f.unique g).2

theorem Retires.unique {a : Machine} (e : Entry c p a) {xs ys : List Event}
    (left : Retires c xs s t) (right : Retires c ys s u) (size : xs.length = ys.length) : t = u := by
  induction left generalizing u ys with
  | done => cases right <;> simp_all
  | next step _ ih =>
    cases right with
    | done => simp at size
    | next other tail =>
      cases step.unique e other
      exact ih tail (by simpa using size)

theorem Retires.away {a : Machine} (e : Entry c p a) {events : List Event}
    (run : Retires c events s t) : ∀ event ∈ events, event.pc ≠ c.returnPC := by
  induction run with
  | done => simp
  | next step _ ih =>
    intro event mem
    rcases List.mem_cons.mp mem with rfl | later
    · cases step with
      | wrapper k _ =>
        change sitePC c.base k ≠ _
        intro eq
        exact e.returnAway.1 (eq ▸ wrapperInside e k)
      | copy k _ =>
        change Copy.RISCV64.sitePC (callee c.base) k ≠ _
        intro eq
        exact e.returnAway.2 (eq ▸ copyInside e k)
    · exact ih event later

end Libp2p.QEvDrop.RISCV64
