import Proofs.QCloseRISCV64Return
import Requirements.QCloseRISCV64Equal

namespace Libp2p.QClose.RISCV64

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs applyPeerWrites_append)
open VarintLength.RISCV64 (applyPeerWrites)

theorem invoke {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) :
    ∃ final, ClosedRun c p s (trace c) final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.returnPC ∧ final.regs.get? .x2 = some c.stack ∧
      final.regs.get? .x1 = some c.returnPC ∧ final.regs.get? .x10 = some (QClose.status c.request) ∧
      final.mem = (result c p s).mem := by
  obtain ⟨ready, started⟩ := setup_run e
  obtain ⟨u, middle⟩ := leaf_run e started
  obtain ⟨final, tail, stable, pc, sp, ra, res, mem⟩ := returned e middle
  exact ⟨final, (started.ran.append middle.nested).append tail, stable, pc, sp, ra, res, mem⟩

theorem ClosedRun.serial {c : Call} {p : Mapping} {s t : Machine} {es : List Observation}
    (run : ClosedRun c p s es t) : Retires c es s t := by
  induction run with
  | done => exact .done _
  | next edge _ ih => exact .next (edge [] (by simp)) ih

theorem ClosedRun.patch {c : Call} {p : Mapping} {s t : Machine} {es : List Observation}
    (run : ClosedRun c p s es t) (writes : List Peer) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    ClosedRun c p (applyPeerWrites s writes) es (applyPeerWrites t writes) := by
  induction run with
  | done => exact .done _
  | next edge _ ih =>
    exact .next (fun extra allowed => by
      simpa only [applyPeerWrites_append] using edge (writes ++ extra)
        (fun a mem => (List.mem_append.mp mem).elim (safe a) (allowed a))) ih

theorem ClosedRun.schedule {c : Call} {p : Mapping} {s t : Machine} {es : List Observation}
    (run : ClosedRun c p s es t) (slots : List (List Peer))
    (length : slots.length = es.length + 1)
    (allowed : ∀ w ∈ slots.flatten, PeerSafe c p w.1) :
    Interleaves c s es slots (applyPeerWrites t slots.flatten) := by
  induction es generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at length
    | cons head rest =>
      have only : rest = [] := by cases rest <;> simp_all
      subst rest
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using
        Interleaves.done (c := c) _ head
  | cons e rest ih =>
    cases slots with
    | nil => simp at length
    | cons first later =>
      cases run with
      | next one tail =>
        have permitFirst : ∀ w ∈ first, PeerSafe c p w.1 := fun w mem => allowed w (by simp [mem])
        have permitLater : ∀ w ∈ later.flatten, PeerSafe c p w.1 := fun w mem => allowed w (by simp [mem])
        have restLen : later.length = rest.length + 1 := by simpa using length
        rw [List.flatten_cons, applyPeerWrites_append]
        exact .cpu (one first permitFirst) (ih (tail.patch first permitFirst) later restLen permitLater)

end Libp2p.QClose.RISCV64
