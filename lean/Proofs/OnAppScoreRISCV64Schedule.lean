import Proofs.OnAppScoreRISCV64Serial
import Requirements.OnAppScoreRISCV64Equal

noncomputable section
namespace Libp2p.OnAppScore.RISCV64
set_option maxRecDepth 14000
set_option maxHeartbeats 6200000
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

omit peerPlacement in
private theorem observed_peers (base : Address) (i : Fin 17) (s : Machine) (writes : List PeerWrite) :
    observed base i (applyPeerWrites s writes) = observed base i s := by
  simp only [observed, applyPeerWrites_regs]

private theorem wrapper_not_return {c : Call} {p : Mapping} {s t u : Machine} (b : Boundary c p s)
    {i : Fin 17} (fetched : fetchedStep c.base i t u) : t.regs.get? .PC ≠ some c.caller := by
  have bounds := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
  have apart := code_span c.base b.textValid (siteAt i).offset 2 (by omega)
  have inside := apart 0 (by decide)
  change c.text.Contains (sitePC c.base i + 0#64) at inside
  rw [BitVec.add_zero] at inside
  intro returned
  have same := Option.some.inj (fetched.1.symm.trans returned)
  exact b.callerAway.1 (same ▸ inside)

private theorem peer_not_return {c : Call} {p : Mapping} {s t u : Machine} (b : Boundary c p s)
    {e : Peer.RISCV64.Event} (cpu : Peer.RISCV64.Step (child c p s) e t u) :
    t.regs.get? .PC ≠ some c.caller := by
  intro returned
  cases cpu with
  | @wrapper i _ _ _ fetched _ =>
    have bound := Peer.RISCV64.site_bounds (show Peer.RISCV64.siteAt i ∈ Peer.RISCV64.sites from
      List.getElem_mem i.isLt)
    have here := region_contains_offset _ b.peerValid (Peer.RISCV64.siteAt i).offset
      (by change _ < Peer.RISCV64.executableExtent; omega)
    have same : (child c p s).base + BitVec.ofNat 64 (Peer.RISCV64.siteAt i).offset = c.caller :=
      Option.some.inj (fetched.1.symm.trans returned)
    exact b.callerAway.2.1 (same ▸ here)
  | leaf _ checked =>
    obtain ⟨site, listed, _, pc, _, _, _, _⟩ := checked.site
    have bounds := (Slot.RISCV64.site_bounds listed).1
    have inside : c.slotText.Contains ((Peer.RISCV64.leafCall (child c p s)).base + BitVec.ofNat 64 site.offset) :=
      region_contains_offset _ b.slotValid _ (by change site.offset < Slot.RISCV64.executableExtent; omega)
    have same := Option.some.inj (pc.symm.trans returned)
    exact b.callerAway.2.2 (same ▸ inside)

theorem child_safe {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s)
    {a : Address} (safe : PeerSafe c p a) : Peer.RISCV64.PeerSafe (child c p s) p a := by
  refine ⟨safe.1,?_⟩
  intro reg member ptr inside
  simp only [Peer.RISCV64.Call.loans,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact safe.2 c.peerText (by simp [Call.loans]) ptr inside
  · exact safe.2 c.slotText (by simp [Call.loans]) ptr inside
  · exact safe.2 c.stack (by simp [Call.loans]) ptr (childFrameSub inside)
  · exact safe.2 c.state (by simp [Call.loans]) ptr inside
  · exact safe.2 c.payload (by simp [Call.loans]) ptr (span_subset (by decide : 8 ≤ 16) ptr inside)
  · exact safe.2 c.stack (by simp [Call.loans]) ptr (childOutSub b.stackValid inside)

theorem Prefix.asClosed {c : Call} {p : Mapping} {s a b t : Machine} {is : List (Fin 17)}
    {events : List Event} (boundary : Boundary c p s) (edges : Prefix c p s is a b)
    (tail : ClosedExecution c p s events b t) :
    ClosedExecution c p s (is.map Event.wrapper ++ events) a t := by
  induction edges with
  | nil => exact tail
  | cons edge _ ih =>
    refine .step (fun writes safe => ?_) (ih tail)
    have fetched := edge.2 writes safe
    exact .wrapper (wrapper_not_return boundary fetched) fetched
      ((observed_peers _ _ _ writes).trans edge.1)

theorem liftPeer {c : Call} {p : Mapping} {s a d t : Machine} {events : List Peer.RISCV64.Event}
    {tail : List Event} (b : Boundary c p s)
    (peer : Peer.RISCV64.ClosedExecution (child c p s) p events a d)
    (finish : ClosedExecution c p s tail d t) :
    ClosedExecution c p s (events.map Event.inner ++ tail) a t := by
  induction peer with
  | done => exact finish
  | step single _ ih =>
    refine .step (fun writes safe => ?_) (ih finish)
    have edge := single writes (fun w hw => child_safe b (safe w hw))
    exact .inner (peer_not_return b edge) edge

theorem ClosedExecution.serial {c : Call} {p : Mapping} {orig a b : Machine} {events : List Event}
    (run : ClosedExecution c p orig events a b) : Retires c p orig events a b := by
  induction run with
  | done s atCaller => exact .done s atCaller
  | step edge _ ih => exact .step (edge [] (by simp)) ih

theorem ClosedExecution.peers {c : Call} {p : Mapping} {orig a b : Machine} {events : List Event}
    (run : ClosedExecution c p orig events a b) (writes : List PeerWrite)
    (allowed : ∀ w ∈ writes, PeerSafe c p w.1) :
    ClosedExecution c p orig events (applyPeerWrites a writes) (applyPeerWrites b writes) := by
  induction run with
  | done s atCaller => exact .done _ (by simpa only [applyPeerWrites_regs] using atCaller)
  | step edge _ ih =>
    refine .step (fun later permits => ?_) ih
    have combined : ∀ w ∈ writes ++ later, PeerSafe c p w.1 := by
      intro w member
      exact (List.mem_append.mp member).elim (allowed w) (permits w)
    simpa only [Slot.RISCV64.applyPeerWrites_append] using edge (writes ++ later) combined

theorem ClosedExecution.schedule {c : Call} {p : Mapping} {orig a b : Machine} {events : List Event}
    (run : ClosedExecution c p orig events a b) (slots : List (List PeerWrite))
    (size : slots.length = events.length + 1) (allowed : ∀ w ∈ slots.flatten, PeerSafe c p w.1) :
    Interleaves c p orig a events slots (applyPeerWrites b slots.flatten) := by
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

end Libp2p.OnAppScore.RISCV64
