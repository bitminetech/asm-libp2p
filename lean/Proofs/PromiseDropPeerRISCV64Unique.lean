import Proofs.PromiseDropPeerRISCV64Boundary

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {c : Call} {p : Mapping} {s t u v : Machine}


theorem wrapperInside (e : Entry c p s) (i : Fin 12) : c.text.Contains (sitePC c.base i) := by
  have b := (site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)).1
  exact region_contains_offset c.text e.textValid (siteAt i).offset
    (by change (siteAt i).offset < executableExtent; omega)

private theorem fetchWrapper {x y : QEvent.RISCV64.Encoding}
    (same : QEvent.RISCV64.Encoding.fetchResult x = QEvent.RISCV64.Encoding.fetchResult y) : x = y := by
  cases x <;> cases y <;> simp_all [QEvent.RISCV64.Encoding.fetchResult]

theorem Step.unique {a : Machine} (_e : Entry c p a) {o : Observation}
    {o' : Observation} (left : Step c.base s t o) (right : Step c.base s u o') : t = u := by
  cases left with
  | wrapper i pc fetch decode retire =>
    cases right with
    | wrapper j pc' fetch' decode' retire' =>
      have encoding : (siteAt i).encoding = (siteAt j).encoding := by
        have same := (EStateM.Result.ok.inj (fetch.symm.trans fetch')).1
        exact fetchWrapper same
      rw [encoding] at decode retire
      have inst := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
      rw [inst] at retire
      exact (EStateM.Result.ok.inj (retire.symm.trans retire')).2
theorem Retires.unique {a : Machine} (e : Entry c p a) {events : List Observation}
    (left : Retires c.base events s t) (right : Retires c.base events s u) : t = u := by
  induction left generalizing u with
  | done => cases right; rfl
  | next step _ ih =>
    cases right with
    | next other tail =>
      cases step.unique e other
      exact ih tail

theorem Retires.away {a : Machine} (e : Entry c p a) {events : List Observation}
    (run : Retires c.base events s t) : ∀ o ∈ events, o.pc ≠ c.returnPC := by
  induction run with
  | done => simp
  | next step _ ih =>
    intro o mem
    rcases List.mem_cons.mp mem with rfl | later
    · cases step with
      | wrapper i _ _ _ _ =>
        change sitePC c.base i ≠ _
        intro eq
        exact e.returnAway (eq ▸ wrapperInside e i)
    · exact ih o later

end Libp2p.PromiseDropPeer.RISCV64
