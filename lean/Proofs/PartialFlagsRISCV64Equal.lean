import Requirements.PartialFlagsRISCV64Equal
import Proofs.PartialFlagsRISCV64Execution

namespace Libp2p.PartialFlags.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchWord patchByte applyPeerWrites view_patch_peer patchWord_byte address_offset region_contains_offset)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

private theorem endsAt {base stop : Address} {s t : Machine} {trace : List Observation}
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

private theorem retiresBefore {base stop : Address} {s t : Machine} {trace : List Observation}
    (run : FirstReturn base stop s trace t) (o : Observation) (seen : o ∈ trace) : o.pc ≠ stop := by
  induction run with
  | done => simp at seen
  | next _ before _ home _ _ _ _ ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · exact fun hit => before (home.trans (congrArg some hit))
    · exact ih later

private theorem eventBound (base : Address) (data : CallData) :
    (publicTrace base data).length ≤ 26 := by
  unfold publicTrace path
  split <;> (try split) <;> simp

private theorem fieldSpan (address : Address) (extent offset width : Nat)
    (valid : (⟨address,extent⟩ : Region).Valid) (fits : offset + width ≤ extent) :
    Span ⟨address,extent⟩ (address + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < extent by omega)

set_option linter.unusedSimpArgs false

private theorem borrowSpan {p : Placement} {s : Machine} {base state query output stop : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data)
    {a : Address} {n : Nat} (borrow : Borrowed state query data a n) :
    Span ⟨state, data.bytes⟩ a n ∨ Span ⟨query,16⟩ a n := by
  have header := entry.geometry.header
  have stateValid : (⟨state,data.bytes⟩ : Region).Valid := by
    have span := entry.geometry.stateSpan
    rw [entry.stateMatches] at span
    exact span
  cases borrow with
  | config => exact .inl (fieldSpan state _ stateConfigOffset 8 stateValid (by
      unfold stateConfigOffset stateSubscriptionTableOffset at *; omega))
  | peer =>
    exact .inr (fun i hi => region_contains_offset _ entry.queryExtent i (by change i < 16; omega))
  | peerTable => exact .inl (fieldSpan state _ statePeerTableOffset 8 stateValid (by
      unfold statePeerTableOffset stateSubscriptionTableOffset at *; omega))
  | capability enabled =>
    have fits := peer_read_fits (entry.geometry.activeTables enabled) (entry.geometry.activePeer enabled)
    apply Or.inl
    unfold Input.capabilityAddress offset
    rw [entry.stateMatches]
    exact fieldSpan state _ _ 8 stateValid fits
  | topic => exact .inr (fieldSpan query 16 topicQueryOffset 8 entry.queryExtent (by decide))
  | topicCount => exact .inl (fieldSpan state _ stateTopicCountOffset 8 stateValid (by
      unfold stateTopicCountOffset stateSubscriptionTableOffset at *; omega))
  | subscriptionTable => exact .inl (fieldSpan state _ stateSubscriptionTableOffset 8 stateValid header)
  | subscription enabled supported =>
    have fits := subscription_read_fits (entry.geometry.activeTables enabled) (entry.geometry.activePeer enabled)
      (entry.geometry.activeTopic enabled supported)
    apply Or.inl
    unfold Input.subscriptionAddress offset
    rw [entry.stateMatches]
    exact fieldSpan state _ _ 8 stateValid fits

private theorem accesses {p : Placement} {s : Machine} {base state query output stop : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data) :
    ∀ obs ∈ publicTrace base data, ∀ a n, obs.data = some (a,n) →
      (Borrowed state query data a n ∧
        (Span ⟨state,data.bytes⟩ a n ∨ Span ⟨query,16⟩ a n)) ∨
      (a = output ∧ n = 8 ∧ Span ⟨output,8⟩ a n) := by
  intro obs seen a n read
  obtain ⟨⟨i, bound⟩, member, rfl⟩ := List.mem_map.mp seen
  have active (h : i ≠ 0 ∧ i ≠ 24 ∧ i ≠ 25 ∧ i ≠ 26 ∧ i ≠ 1 ∧ i ≠ 23) :
      data.snapshot.enabled ≠ 0#64 := by
    intro disabled
    simp [path, disabled, Fin.ext_iff, h] at member
    rcases member with hit | hit | hit | hit
    · exact h.2.2.2.2.2 (hit.trans rfl)
    · exact h.2.1 (hit.trans rfl)
    · exact h.2.2.1 (hit.trans rfl)
    · exact h.2.2.2.1 (hit.trans rfl)
  have supported (h : i = 11 ∨ i = 13 ∨ i = 16 ∨ i = 19) :
      negotiated data.snapshot.capability = true := by
    by_cases enabled : data.snapshot.enabled = 0#64
    · simp [path, enabled, Fin.ext_iff] at member
      omega
    · cases support : negotiated data.snapshot.capability
      · simp [path, enabled, support, Fin.ext_iff] at member
        omega
      · rfl
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by omega
  have located : Borrowed state query data a n ∨ (a = output ∧ n = 8) := by
    rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [projected, event, entry.stateMatches, entry.queryMatches, entry.outputMatches] at read
    all_goals obtain ⟨rfl,rfl⟩ := read
    · exact .inl Borrowed.config
    · exact .inl (Borrowed.peer (active (by decide)))
    · exact .inl (Borrowed.peerTable (active (by decide)))
    · exact .inl (Borrowed.capability (active (by decide)))
    · exact .inl (Borrowed.topicCount (active (by decide)) (supported (by decide)))
    · exact .inl (Borrowed.topic (active (by decide)) (supported (by decide)))
    · exact .inl (Borrowed.subscriptionTable (active (by decide)) (supported (by decide)))
    · exact .inl (Borrowed.subscription (active (by decide)) (supported (by decide)))
    · exact .inr ⟨rfl,rfl⟩
  rcases located with borrow | ⟨rfl,rfl⟩
  · exact .inl ⟨borrow, borrowSpan entry borrow⟩
  · exact .inr ⟨rfl,rfl,fun i hi => region_contains_offset _ entry.outputExtent i hi⟩

private theorem outputMatched {p : Placement} {s final : Machine} {base state query output stop word : Address}
    {data : CallData} (entry : Boundary p s base state query output stop data)
    (memory : final.mem = (patchWord s (p.physical output) word).mem) : OutputMatches p final output word := by
  intro i bound
  have byte := patchWord_byte s (p.physical output) word i bound
  rw [← entry.contiguous i bound, ← memory] at byte
  change (final.mem[(p.physical (output + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [byte]
  rfl

private theorem outputPeers {p : Placement} {final : Machine} {output word : Address}
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i < 8, p.physical (output + BitVec.ofNat 64 i) ≠ w.1)
    (matched : OutputMatches p final output word) : OutputMatches p (applyPeerWrites final writes) output word := by
  intro i bound
  have bytes : (p.view (applyPeerWrites final writes)).byteAt (output + BitVec.ofNat 64 i) =
      (p.view final).byteAt (output + BitVec.ofNat 64 i) := by
    clear matched
    induction writes generalizing final with
    | nil => rfl
    | cons w rest ih =>
      change (p.view (applyPeerWrites (patchByte final w.1 w.2) rest)).byteAt _ = _
      rw [ih (fun v member => apart v (by simp [member]))]
      exact view_patch_peer p final w.1 _ w.2 (apart w (by simp) i bound)
  exact bytes.trans (matched i bound)

private theorem concurrency : ConcurrencyClaim := by
  intro p s base state query output stop data entry slots size allowed
  obtain ⟨final, run, _, status, memory⟩ := referenceExecution entry
  have scheduled := run.schedule slots size allowed
  have result := outputMatched entry memory
  refine ⟨applyPeerWrites final slots.flatten, scheduled, by rw [applyPeerWrites_regs]; exact status, ?_⟩
  apply outputPeers slots.flatten ?_ result
  intro w member i bound
  rw [entry.contiguous i bound]
  exact Ne.symm ((allowed w member).2.2.2.1 i bound)

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro p s base state query output stop data entry
    obtain ⟨final, run, _, status, memory⟩ := referenceExecution entry
    exact ⟨final, run.serial, status, outputMatched entry memory⟩
  · intro p s base state query output stop data entry
    obtain ⟨final, run, stable, _, _⟩ := referenceExecution entry
    exact ⟨final, run.serial, endsAt run.serial, stable.registers⟩
  · intro p s base state query output stop data entry
    obtain ⟨final, run, _, _, memory⟩ := referenceExecution entry
    exact ⟨final, run.serial, fun a outside => by rw [memory]; exact patchWord_outside _ _ _ _ outside,
      accesses entry⟩
  · intro p s base state query output stop data entry
    obtain ⟨final, run, _, _, _⟩ := referenceExecution entry
    exact ⟨final, run.serial, eventBound _ _, fun _ _ repeated => deterministic run.serial repeated,
      retiresBefore run.serial⟩
  · exact concurrency
  · intro p s t base state query output stop data other source target enabled support capability subscribed
    obtain ⟨left, before, _⟩ := referenceExecution source
    obtain ⟨right, after, _⟩ := referenceExecution target
    refine ⟨left, right, before.serial, after.serial, ?_⟩
    unfold publicTrace path
    rw [enabled, support]
    apply List.map_congr_left
    intro site _
    unfold projected
    simp [source.stateMatches, source.queryMatches, source.outputMatches, target.stateMatches,
      target.queryMatches, target.outputMatches, capability, subscribed]
  · intro p s base state query output stop data entry
    obtain ⟨final, run, _, status, memory⟩ := referenceExecution entry
    exact ⟨final, run.serial, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base state query output stop data entry
    obtain ⟨final, run, _⟩ := referenceExecution entry
    exact ⟨final, run.serial, eventBound _ _⟩
  · intro p s base state query output stop data entry
    obtain ⟨final, run, stable, _, memory⟩ := referenceExecution entry
    exact ⟨final, run.serial, stable, memory⟩

end Libp2p.PartialFlags.RISCV64
