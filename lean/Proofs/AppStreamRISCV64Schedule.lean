import Proofs.AppStreamRISCV64Fields

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine executeScalar)
open MplexHeader.RISCV64 (Outside physicalApart)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 write_x1 write_x5)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers region_contains_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]
variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 23}

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

omit inner in
private theorem observed_peers (base : Address) (i : Fin 23) (s : Machine) (writes : List Peer) :
    observed base i (applyPeerWrites s writes) = observed base i s := by
  simp only [observed, applyPeerWrites_regs]

private theorem wrapper_not_return {c : Call} {p : Mapping} {s t u : Machine} (b : Boundary c p s)
    {i : Fin 23} (fetched : fetchedStep c.base i t u) : t.regs.get? .PC ≠ some c.caller := by
  have bounds := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
  have apart := code_span c.base b.textValid (siteAt i).offset 2 (by omega)
  have inside := apart 0 (by decide)
  change c.text.Contains (sitePC c.base i + 0#64) at inside
  rw [BitVec.add_zero] at inside
  intro returned
  have same := Option.some.inj (fetched.1.symm.trans returned)
  exact b.callerAway.1 (same ▸ inside)

theorem Prefix.asClosed {c : Call} {p : Mapping} {s a b t : Machine} {is : List (Fin 23)}
    {events : List Event} (boundary : Boundary c p s) {slot : Nat} (edges : Prefix c p slot is a b)
    (tail : ClosedExecution c p events b t) :
    ClosedExecution c p (is.map (fun i => Event.wrapper i slot) ++ events) a t := by
  induction edges with
  | nil => exact tail
  | cons edge _ ih =>
    refine .step (fun writes safe => ?_) (ih tail)
    have fetched := edge.2 writes safe
    exact .wrapper (wrapper_not_return boundary fetched) fetched
      ((observed_peers _ _ _ writes).trans edge.1)

theorem ClosedExecution.serial {c : Call} {p : Mapping} {a b : Machine} {events : List Event}
    (run : ClosedExecution c p events a b) : Retires c events a b := by
  induction run with
  | done s atCaller => exact .done s atCaller
  | step edge _ ih => exact .step (edge [] (by simp)) ih

theorem ClosedExecution.peers {c : Call} {p : Mapping} {a b : Machine} {events : List Event}
    (run : ClosedExecution c p events a b) (writes : List Peer)
    (allowed : ∀ w ∈ writes, PeerSafe c p w.1) :
    ClosedExecution c p events (applyPeerWrites a writes) (applyPeerWrites b writes) := by
  induction run with
  | done s atCaller => exact .done _ (by simpa only [applyPeerWrites_regs] using atCaller)
  | step edge _ ih =>
    refine .step (fun later permits => ?_) ih
    have combined : ∀ w ∈ writes ++ later, PeerSafe c p w.1 := by
      intro w member
      exact (List.mem_append.mp member).elim (allowed w) (permits w)
    simpa only [Slot.RISCV64.applyPeerWrites_append] using edge (writes ++ later) combined

theorem ClosedExecution.schedule {c : Call} {p : Mapping} {a b : Machine} {events : List Event}
    (run : ClosedExecution c p events a b) (slots : List (List Peer))
    (size : slots.length = events.length + 1) (allowed : ∀ w ∈ slots.flatten, PeerSafe c p w.1) :
    Interleaves c p a events slots (applyPeerWrites b slots.flatten) := by
  induction events generalizing a b slots with
  | nil =>
    cases run with
    | done s atCaller =>
      cases slots with
      | nil => simp at size
      | cons first rest =>
        have tailNil : rest = [] := by cases rest <;> simp_all
        subst rest
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at allowed ⊢
        exact .done _ atCaller first allowed
  | cons event events ih =>
    cases run with
    | step edge tail =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = events.length + 1 := by simpa using size
        have firstAllowed : ∀ w ∈ first, PeerSafe c p w.1 := by
          intro w member
          exact allowed w (by simp [member])
        have laterAllowed : ∀ w ∈ later.flatten, PeerSafe c p w.1 := by
          intro w member
          exact allowed w (by simp [member])
        have rest := ih (tail.peers first firstAllowed) later laterSize laterAllowed
        simp only [List.flatten_cons, Slot.RISCV64.applyPeerWrites_append]
        exact .step (edge first firstAllowed) firstAllowed rest

end Libp2p.AppStream.RISCV64
