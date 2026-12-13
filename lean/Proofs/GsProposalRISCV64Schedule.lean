import Proofs.GsProposalRISCV64Steps

noncomputable section
namespace Libp2p.GsProposal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation granulesAt)
open VarintLength.RISCV64 (patchByte applyPeerWrites applyPeerWrites_regs applyPeerWrites_append address_offset)

theorem Closed.prefix {p : Placement} {c : Call} {s t : Machine}
    {events : List Observation} (run : Closed p c s events t)
    (writes : List (Address × BitVec 8)) (allowed : ∀ w ∈ writes, PeerSafe p c w.1) :
    Closed p c (applyPeerWrites s writes) events (applyPeerWrites t writes) := by
  induction run with
  | done s returned => exact .done _ (by simpa only [applyPeerWrites_regs] using returned)
  | next step rest ih =>
    apply Closed.next ?_ ih
    intro later permitted
    have both : ∀ w ∈ writes ++ later, PeerSafe p c w.1 := by
      intro w member
      simp only [List.mem_append] at member
      exact member.elim (allowed w) (permitted w)
    simpa only [applyPeerWrites_append] using step (writes ++ later) both

theorem Interleaves.peers_before {p : Placement} {c : Call} {s t : Machine}
    {events : List Observation} (writes : List (Address × BitVec 8))
    (allowed : ∀ w ∈ writes, PeerSafe p c w.1)
    (run : Interleaves p c (applyPeerWrites s writes) events t) : Interleaves p c s events t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w rest ih =>
    apply Interleaves.peer w.1 w.2 (allowed w (by simp))
    apply ih (by intro v member; exact allowed v (by simp [member]))
    exact run

/-- Given proved closed locality, all finite slots of peer stores have the serial result. -/
theorem Closed.schedule {p : Placement} {c : Call} {s t : Machine}
    {events : List Observation} (run : Closed p c s events t)
    (slots : List (List (Address × BitVec 8))) (size : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, PeerSafe p c w.1) :
    Interleaves p c s events (applyPeerWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state returned =>
      cases slots with
      | nil => simp at size
      | cons first rest =>
        have nil : rest = [] := by cases rest <;> simp_all
        subst rest
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        apply Interleaves.peers_before first
        · intro w member; apply allowed w; simp [member]
        · exact .done _ (by simpa only [applyPeerWrites_regs] using returned)
  | cons event events ih =>
    cases run with
    | next step rest =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = events.length + 1 := by simpa using size
        have firstAllowed : ∀ w ∈ first, PeerSafe p c w.1 := by intro w member; apply allowed w; simp [member]
        have laterAllowed : ∀ w ∈ later.flatten, PeerSafe p c w.1 := by intro w member; apply allowed w; simp [member]
        have prefixed := rest.prefix first firstAllowed
        have scheduled := ih prefixed later laterSize laterAllowed
        have one := Interleaves.cpu (step first firstAllowed) scheduled
        have all := Interleaves.peers_before first firstAllowed one
        simpa only [List.flatten_cons, applyPeerWrites_append] using all


theorem Closed.serial {p c s t events} (closed : Closed p c s events t) :
    Retires c s events t := by
  induction closed with
  | done s returned => exact .done s returned
  | next step _ tail => exact .next (step [] (by simp)) tail

private theorem stop_slot {c : Call} {s t : Machine} {event : Observation}
    (step : Step c event s t) : s.regs.get? .PC ≠ some c.stop := by
  obtain ⟨_, away, _⟩ := step.site
  exact away

private theorem site_injective (base : Address) (i j : Fin 18)
    (same : sitePC base i = sitePC base j) : i = j := by
  have range : ∀ i : Fin 18, (siteAt i).offset < 2^64 := by decide +kernel
  have distinct : ∀ i j : Fin 18, (siteAt i).offset = (siteAt j).offset → i = j := by decide +kernel
  apply distinct
  have low := congrArg (fun x : Address => (x - base).toNat) same
  simp only [sitePC] at low
  rw [BitVec.add_comm base (BitVec.ofNat 64 (siteAt i).offset),
    BitVec.add_comm base (BitVec.ofNat 64 (siteAt j).offset)] at low
  simpa only [BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (range i),
    Nat.mod_eq_of_lt (range j)] using low

theorem Step.deterministic {c : Call} {s a b : Machine} {left right : Observation}
    (l : Step c left s a) (r : Step c right s b) : a = b ∧ left = right := by
  obtain ⟨i, _, lc, rfl⟩ := l.site
  obtain ⟨j, _, rc, rfl⟩ := r.site
  have same := site_injective c.base i j (Option.some.inj (lc.1.symm.trans rc.1))
  subst j
  exact ⟨(EStateM.Result.ok.inj (lc.2.2.2.symm.trans rc.2.2.2)).2, rfl⟩

theorem Retires.deterministic {c : Call} {s a b : Machine} {left right : List Observation}
    (l : Retires c s left a) (r : Retires c s right b) : a = b ∧ left = right := by
  induction l generalizing b right with
  | done initial done =>
    cases r with
    | done => exact ⟨rfl, rfl⟩
    | next step _ => exact False.elim (stop_slot step done)
  | next step rest ih =>
    cases r with
    | done _ done => exact False.elim (stop_slot step done)
    | next other tail =>
      obtain ⟨rfl, rfl⟩ := step.deterministic other
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false
variable (p : Placement) (c : Call) (s : Machine)

private theorem trace0 (e : Entry p c s) :
    observation c 0 s =
      ⟨sitePC c.base 0, granulesAt (sitePC c.base 0) (siteAt 0).encoding,
        slotAccess c (selected p s c) 0⟩ := by
  unfold observation slotAccess
  dsimp only
  rw [e.configArg]
  rfl

private theorem trace1 (e : Entry p c s) :
    observation c 1 (state1 p c s) =
      ⟨sitePC c.base 1, granulesAt (sitePC c.base 1) (siteAt 1).encoding,
        slotAccess c (selected p s c) 1⟩ := by
  unfold observation slotAccess
  dsimp only
  rw [show (state1 p c s).regs.get? .x10 = some c.config from by
    simp (disch := decide) only [state1, writeAdvanced, prepared, read_put_other, e.configArg]]
  rfl

private theorem trace2 (e : Entry p c s) :
    observation c 2 (state2 p c s) =
      ⟨sitePC c.base 2, granulesAt (sitePC c.base 2) (siteAt 2).encoding,
        slotAccess c (selected p s c) 2⟩ := by
  unfold observation slotAccess
  dsimp only
  rw [(((stable_path p c s e).2.1).1.registers .x11 rfl).trans e.inputArg]
  rfl

private theorem trace12 (e : Entry p c s) :
    observation c 12 (state12 p c s) =
      ⟨sitePC c.base 12, granulesAt (sitePC c.base 12) (siteAt 12).encoding,
        slotAccess c (selected p s c) 12⟩ := by
  unfold observation slotAccess
  dsimp only
  have address : ((state12 p c s)).regs.get? .x6 = some (wordAddress p c s) := by
    simp (disch := decide) only [state12, writeAdvanced, prepared, read_put_other, read_put]
  rw [address, selected_address p c s e]
  rfl

private theorem trace13 (e : Entry p c s) :
    observation c 13 (state13 p c s) =
      ⟨sitePC c.base 13, granulesAt (sitePC c.base 13) (siteAt 13).encoding,
        slotAccess c (selected p s c) 13⟩ := by
  unfold observation slotAccess
  dsimp only
  have address : ((state13 p c s)).regs.get? .x6 = some (wordAddress p c s) := by
    simp (disch := decide) only [state13, state12, writeAdvanced, prepared, read_put_other, read_put]
  rw [address, selected_address p c s e]
  rfl

private theorem trace14 (e : Entry p c s) :
    observation c 14 (state14 p c s) =
      ⟨sitePC c.base 14, granulesAt (sitePC c.base 14) (siteAt 14).encoding,
        slotAccess c (selected p s c) 14⟩ := by
  unfold observation slotAccess
  dsimp only
  rw [(((stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.2.2.1).1.registers .x12 rfl).trans e.outputArg]
  rfl

private theorem trace15 (e : Entry p c s) :
    observation c 15 (state15 p c s) =
      ⟨sitePC c.base 15, granulesAt (sitePC c.base 15) (siteAt 15).encoding,
        slotAccess c (selected p s c) 15⟩ := by
  unfold observation slotAccess
  dsimp only
  rw [(((stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1.registers .x12 rfl).trans e.outputArg]
  rfl

set_option maxHeartbeats 1600000 in
theorem actual_path (e : Entry p c s) :
    Closed p c s (publicTrace c (selected p s c)) (state18 p c s) := by
  have chronological : Closed p c s [
    observation c 0 s,
    observation c 1 (state1 p c s),
    observation c 2 (state2 p c s),
    observation c 3 (state3 p c s),
    observation c 4 (state4 p c s),
    observation c 5 (state5 p c s),
    observation c 6 (state6 p c s),
    observation c 7 (state7 p c s),
    observation c 8 (state8 p c s),
    observation c 9 (state9 p c s),
    observation c 10 (state10 p c s),
    observation c 11 (state11 p c s),
    observation c 12 (state12 p c s),
    observation c 13 (state13 p c s),
    observation c 14 (state14 p c s),
    observation c 15 (state15 p c s),
    observation c 16 (state16 p c s),
    observation c 17 (state17 p c s)] (state18 p c s) :=
    (step0 p c s e).cons ((step1 p c s e).cons ((step2 p c s e).cons ((step3 p c s e).cons ((step4 p c s e).cons ((step5 p c s e).cons ((step6 p c s e).cons ((step7 p c s e).cons ((step8 p c s e).cons ((step9 p c s e).cons ((step10 p c s e).cons ((step11 p c s e).cons ((step12 p c s e).cons ((step13 p c s e).cons ((step14 p c s e).cons ((step15 p c s e).cons ((step16 p c s e).cons ((step17 p c s e).cons (.done _ (final_pc p c s)))))))))))))))))))
  rw [trace0 p c s e, trace1 p c s e, trace2 p c s e, trace12 p c s e, trace13 p c s e, trace14 p c s e, trace15 p c s e] at chronological
  exact chronological

end Libp2p.GsProposal.RISCV64
