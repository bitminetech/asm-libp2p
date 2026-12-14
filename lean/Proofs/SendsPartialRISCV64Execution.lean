import Proofs.SendsPartialRISCV64Return
import Requirements.SendsPartialRISCV64Equal

namespace Libp2p.SendsPartial.RISCV64

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs applyPeerWrites_append)
open VarintLength.RISCV64 (applyPeerWrites)

theorem ClosedRun.append {c : Call} {p : Placement}
    {s t u : Machine} {es fs : List Observation}
    (first : ClosedRun c p s es t) (later : ClosedRun c p t fs u) :
    ClosedRun c p s (es ++ fs) u := by
  induction first with
  | done => exact later
  | next edge _ ih => exact .next edge (ih later)

theorem invoke {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    ∃ final, ClosedRun c p s (trace c) final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.stop ∧ final.regs.get? .x2 = some c.stack ∧
      final.regs.get? .x1 = some c.stop ∧ final.regs.get? .x10 = some status ∧
      final.mem = (finalState c p s).mem := by
  obtain ⟨a, first⟩ := prefix_run e
  obtain ⟨b, flags⟩ := returnsFlags e first
  obtain ⟨d, bridge⟩ := bridge_run e flags
  obtain ⟨u, topic⟩ := returnsTopic e bridge
  obtain ⟨t, finish⟩ := suffix_run e topic
  exact ⟨t, (((first.ran.append flags.ran).append bridge.ran).append topic.ran).append finish.tail,
    finish.stable, finish.pc, finish.sp, finish.link, finish.value, finish.memory⟩

theorem ClosedRun.serial {c : Call} {p : Placement} {s t : Machine} {es : List Observation}
    (run : ClosedRun c p s es t) : Retires c es s t := by
  induction run with
  | done => exact .done _
  | next edge _ ih => exact .next (edge [] (by simp)) ih

theorem ClosedRun.patch {c : Call} {p : Placement} {s t : Machine} {es : List Observation}
    (run : ClosedRun c p s es t) (writes : List Peer) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    ClosedRun c p (applyPeerWrites s writes) es (applyPeerWrites t writes) := by
  induction run with
  | done => exact .done _
  | next edge _ ih =>
    exact .next (fun extra allowed => by
      simpa only [applyPeerWrites_append] using edge (writes ++ extra)
        (fun a mem => (List.mem_append.mp mem).elim (safe a) (allowed a))) ih

theorem ClosedRun.schedule {c : Call} {p : Placement} {s t : Machine} {es : List Observation}
    (run : ClosedRun c p s es t) (slots : List (List Peer))
    (length : slots.length = es.length + 1)
    (allowed : ∀ w ∈ slots.flatten, PeerSafe c p w.1) :
    Interleaves c es slots s (applyPeerWrites t slots.flatten) := by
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

end Libp2p.SendsPartial.RISCV64
