import Proofs.OutDropRISCV64Unique

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

theorem halves {r : Region} {pc a : Address} {n : Nat} (all : Span r pc 4)
    (member : (a,n) = (pc,4) ∨ (a,n) = (pc,2) ∨ (a,n) = (pc + 2#64,2)) : Span r a n := by
  simp only [Prod.mk.injEq] at member
  rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact all
  · exact fun j hj => all j (by omega)
  · exact Copy.RISCV64.span_slice (offset := 2) all (by decide)

theorem Step.footprint {b : Machine} (e : Entry c p b) {event : Event} (step : Step c s t event)
    (a : Address) (n : Nat) (member : (a,n) ∈ event.fetch) : Span c.text a n ∨ Span c.copyText a n := by
  cases step with
  | wrapper k _ =>
    left
    have span : Span c.text (sitePC c.base k) 4 := code_span c.base e.textValid _
      4 (site_bounds (siteMember k)).1
    apply halves span
    change (a,n) ∈ QEvent.RISCV64.granulesAt (sitePC c.base k) (siteAt k).encoding at member
    unfold QEvent.RISCV64.granulesAt at member
    split at member
    · exact .inl (List.mem_singleton.mp member)
    · right
      split at member
      · exact .inl (List.mem_singleton.mp member)
      · exact (List.mem_cons.mp member).imp_right List.mem_singleton.mp
  | @copy k _ =>
    right
    apply halves (Copy.RISCV64.site_exec_footprint (base := callee c.base) e.copyValid k)
    change (a,n) ∈ VarintLength.RISCV64.granulesAt (Copy.RISCV64.sitePC (callee c.base) k)
      (Copy.RISCV64.siteAt k).encoding at member
    unfold VarintLength.RISCV64.granulesAt at member
    split at member
    · exact .inl (List.mem_singleton.mp member)
    · right
      split at member
      · exact .inl (List.mem_singleton.mp member)
      · exact (List.mem_cons.mp member).imp_right List.mem_singleton.mp

theorem Retires.footprint {b : Machine} (e : Entry c p b) {events : List Event}
    (run : Retires c events s t) :
    ∀ event ∈ events, ∀ a n, (a,n) ∈ event.fetch → Span c.text a n ∨ Span c.copyText a n := by
  induction run with
  | done => simp
  | next step _ ih =>
    intro event mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact step.footprint e
    · exact ih event later

end Libp2p.OutDrop.RISCV64
