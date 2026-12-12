import Proofs.QResetRISCV64Call

noncomputable section
namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (mapped_equal)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false

inductive Closed (c : Call) (p : Mapping) : List QEvent.RISCV64.Observation → Machine → Machine → Prop
  | done (s : Machine) : Closed c p [] s s
  | next {s t u : Machine} {event : QEvent.RISCV64.Observation} {tail : List QEvent.RISCV64.Observation}
      (step : ∀ peers, (∀ w ∈ peers, PeerSafe c p w.1) →
        Step c (applyPeerWrites s peers) (applyPeerWrites t peers) event) :
      Closed c p tail t u → Closed c p (event :: tail) s u

theorem Closed.append {c : Call} {p : Mapping} {s t u : Machine} {a b : List QEvent.RISCV64.Observation}
    (before : Closed c p a s t) (after : Closed c p b t u) : Closed c p (a ++ b) s u := by
  induction before with
  | done => exact after
  | next step _ ih => exact .next step (ih after)

theorem Prefix.closed {c : Call} {p : Mapping} {s t : Machine} {sites : List (Fin 21)}
    (run : Prefix c p sites s t) : Closed c p (sites.map (wrapperEvent c)) s t := by
  induction run with
  | nil => exact .done _
  | @cons i t u is rest ran later ih =>
    refine .next (fun writes safe => ?_) ih
    have same := ran.1
    have peered : observed c i (applyPeerWrites t writes) = wrapperEvent c i := by
      simp only [observed, VarintLength.RISCV64.applyPeerWrites_regs] at same ⊢
      exact same
    exact peered ▸ Step.wrapper _ (ran.2 writes safe)

theorem Closed.serial {c : Call} {p : Mapping} {s t : Machine} {events : List QEvent.RISCV64.Observation}
    (run : Closed c p events s t) : Retires c events s t := by
  induction run with
  | done => exact .done _
  | next one _ ih => exact .next (one [] (by simp)) ih

theorem lift_leaf {c : Call} {p : Mapping} {s t u : Machine} {events : List QEvent.RISCV64.Observation}
    (b : Entry c p s) (steps : QEvent.RISCV64.ClosedExecution c.offer.base c.offer.stop
      (QEvent.RISCV64.PeerSafe c.offer p) t events u) : Closed c p events t u := by
  induction steps with
  | done => exact .done _
  | next step _ ih =>
    exact .next (fun writes safe => .callee (step writes (fun w present => b.leafPeer (safe w present)))) ih

theorem frame_other_word {c : Call} {p : Mapping} {s t : Machine} (b : Entry c p s)
    {off other : Nat} (offSpan : off + 8 ≤ 48) (otherSpan : other + 8 ≤ 48)
    (outside : off + 8 ≤ other ∨ other + 8 ≤ off) (allowed : c.writable (c.slot other))
    (value : Address) :
    mappedBytes (p.view (patchWord t (p.physical (c.slot other)) value)) (c.slot off) 8 =
      mappedBytes (p.view t) (c.slot off) 8 := by
  apply mapped_equal
  intro i hi
  change ((patchWord t (p.physical (c.slot other)) value).mem[
      (p.physical (c.slot off + BitVec.ofNat 64 i)).toNat]?).getD 0 =
    (t.mem[(p.physical (c.slot off + BitVec.ofNat 64 i)).toNat]?).getD 0
  rw [ShellPollSet.RISCV64.patchWord_outside]
  intro j hj same
  have a := slotSpan b.frameValid off offSpan i hi
  have z := slotSpan b.frameValid other otherSpan j hj
  apply b.injectiveFrame _ _ a z _ (same.trans (b.contiguous _ allowed _ hj).symm)
  rw [frame_slot, frame_slot]
  intro eq
  have sum := congrArg BitVec.toNat ((BitVec.add_right_inj c.frameBase).mp eq)
  simp only [BitVec.toNat_ofNat] at sum
  rw [Nat.mod_eq_of_lt (by omega : off + i < 2^64), Nat.mod_eq_of_lt (by omega : other + j < 2^64)] at sum
  omega

theorem frame_state_word {c : Call} {p : Mapping} {s t : Machine} (b : Entry c p s)
    {off other : Nat} (offSpan : off + 8 ≤ c.request.header.size.toNat) (otherSpan : other + 8 ≤ 48)
    (allowed : c.writable (c.slot other)) (value : Address) :
    mappedBytes (p.view (patchWord t (p.physical (c.slot other)) value)) (c.queue off) 8 =
      mappedBytes (p.view t) (c.queue off) 8 := by
  apply mapped_equal
  intro i hi
  change ((patchWord t (p.physical (c.slot other)) value).mem[
      (p.physical (c.queue off + BitVec.ofNat 64 i)).toNat]?).getD 0 =
    (t.mem[(p.physical (c.queue off + BitVec.ofNat 64 i)).toNat]?).getD 0
  rw [ShellPollSet.RISCV64.patchWord_outside]
  intro j hj same
  have inside : c.state.Contains (c.queue off + BitVec.ofNat 64 i) := by
    unfold Call.queue
    rw [address_offset]
    exact region_contains_offset _ b.stateValid _ (by change _ < c.request.header.size.toNat; omega)
  exact b.frameState _ (slotSpan b.frameValid other otherSpan j hj) _ inside
    ((b.contiguous _ allowed _ hj).trans same.symm)

theorem written_word {c : Call} {p : Mapping} {s t : Machine} (b : Entry c p s)
    {a : Address} (allowed : c.writable a) (value : Address) :
    mappedBytes (p.view (patchWord t (p.physical a) value)) a 8 = value := by
  exact MplexHeader.RISCV64.mapped_saved_word p t a value (b.contiguous _ allowed)

end Libp2p.QReset.RISCV64
