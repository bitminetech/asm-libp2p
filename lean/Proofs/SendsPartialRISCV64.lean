import Proofs.SendsPartialRISCV64Properties

namespace Libp2p.SendsPartial.RISCV64

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs)
open VarintLength.RISCV64 (region_contains_offset)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

private theorem stack_bytes {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    (k : Fin 6) : Span c.frame (c.slot k.val) 8 :=
  slotSpan (e.valid c.frame (by simp [Call.regions])) k

private theorem wrap_data {c : Call} {p : Placement} {s : Machine}
    (e : Entry c p s) (j : Fin 27) {w : Bool} {a : Address} {n : Nat}
    (seen : (wrapperEvent c j).data = some (w,a,n)) (i : Nat) (hi : i < n) :
    Allowed c w (a + BitVec.ofNat 64 i) := by
  obtain ⟨j,bound⟩ := j
  have all : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 := by omega
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wrapperEvent] at seen
  all_goals obtain ⟨rfl,rfl,rfl⟩ := seen
  all_goals first
    | exact .inl (stack_bytes e 0 i hi)
    | exact .inl (stack_bytes e 1 i hi)
    | exact .inl (stack_bytes e 2 i hi)
    | exact .inl (stack_bytes e 3 i hi)
    | exact .inl (stack_bytes e 4 i hi)
    | exact .inl (stack_bytes e 5 i hi)
    | exact .inr (.inl (region_contains_offset c.outputRegion (e.valid _ (by simp [Call.regions])) i hi))
    | exact .inr (.inr ⟨rfl,.inl (topic_field_span e i hi)⟩)

private theorem flags_write {c : Call} {leaf : PartialFlags.RISCV64.Observation}
    (member : leaf ∈ PartialFlags.RISCV64.publicTrace (flagsEntry c.base) c.flagsCall)
    {a : Address} {n : Nat} (data : leaf.data = some (a,n))
    (write : (leaf.pc == flagsEntry c.base + 80) = true) : a = c.slot 4 ∧ n = 8 := by
  obtain ⟨⟨j,bound⟩,_,rfl⟩ := List.mem_map.mp member
  have all : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 := by omega
  have other : ∀ k : Fin 27, k.val ≠ 24 →
      BitVec.ofNat 64 (PartialFlags.RISCV64.siteAt k).offset ≠ 80#64 := by decide +kernel
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [PartialFlags.RISCV64.projected, PartialFlags.RISCV64.event] at data
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals first
    | exact ⟨rfl,rfl⟩
    | have same := eq_of_beq write
      have wrong := (BitVec.add_right_inj (flagsEntry c.base)).mp same
      exact False.elim (other _ (by simp) wrong)

private theorem flags_data {c : Call} {p : Placement} {s t : Machine}
    (e : Entry c p s) (ready : FlagsReady c p s t) {leaf : PartialFlags.RISCV64.Observation}
    (member : leaf ∈ PartialFlags.RISCV64.publicTrace (flagsEntry c.base) c.flagsCall)
    {w : Bool} {a : Address} {n : Nat}
    (seen : (flagsEvent c leaf).data = some (w,a,n)) (i : Nat) (hi : i < n) :
    Allowed c w (a + BitVec.ofNat 64 i) := by
  cases data : leaf.data with
  | none => simp [flagsEvent, data] at seen
  | some dataValue =>
    obtain ⟨address,width⟩ := dataValue
    simp [flagsEvent, data] at seen
    obtain ⟨rfl,rfl,rfl⟩ := seen
    cases mark : (leaf.pc == flagsEntry c.base + 80)
    · have h := PartialFlags.RISCV64.equal.memorySafety p t (flagsEntry c.base)
        c.state c.query (c.slot 4) (flagsResume c.base) (liveFlags c p t) (flagsBoundary e ready)
      obtain ⟨_,_,_,access⟩ := h
      rw [← flagsTrace e ready] at member
      rcases access leaf member address width data with ⟨_,state | query⟩ | ⟨rfl,rfl,_⟩
      · exact .inr (.inr ⟨rfl,.inl (state i hi)⟩)
      · exact .inr (.inr ⟨rfl,.inr (query i hi)⟩)
      · exact .inl (stack_bytes e 4 i hi)
    · obtain ⟨rfl,rfl⟩ := flags_write member data mark
      exact .inl (stack_bytes e 4 i hi)

private theorem topic_data {c : Call} {p : Placement} {s : Machine}
    (e : Entry c p s) {leaf : TopicAt.RISCV64.Observation}
    (member : leaf ∈ TopicAt.RISCV64.trace c.topicCall) {w : Bool} {a : Address} {n : Nat}
    (seen : (topicEvent c leaf).data = some (w,a,n)) (i : Nat) (hi : i < n) :
    Allowed c w (a + BitVec.ofNat 64 i) := by
  obtain ⟨⟨j,bound⟩,_,rfl⟩ := List.mem_map.mp member
  have all : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [topicEvent, TopicAt.RISCV64.expectedEvent, TopicAt.RISCV64.sitePC] at seen
  all_goals obtain ⟨rfl,rfl,rfl⟩ := seen
  · have span := topicReadableSpan e (.inl rfl)
    rcases span with h | h
    · exact .inr (.inr ⟨by simp [Call.topicCall, TopicAt.RISCV64.siteAt, TopicAt.RISCV64.sites, BitVec.add_right_inj],.inr (h i hi)⟩)
    · exact .inr (.inr ⟨by simp [Call.topicCall, TopicAt.RISCV64.siteAt, TopicAt.RISCV64.sites, BitVec.add_right_inj],.inl (h i hi)⟩)
  · have span := topicReadableSpan e (.inr rfl)
    rcases span with h | h
    · exact .inr (.inr ⟨by simp [Call.topicCall, TopicAt.RISCV64.siteAt, TopicAt.RISCV64.sites, BitVec.add_right_inj],.inr (h i hi)⟩)
    · exact .inr (.inr ⟨by simp [Call.topicCall, TopicAt.RISCV64.siteAt, TopicAt.RISCV64.sites, BitVec.add_right_inj],.inl (h i hi)⟩)
  · exact .inl (stack_bytes e 5 i hi)

private theorem all_data {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    (event : Observation) (member : event ∈ trace c) (w : Bool) (a : Address) (n : Nat)
    (data : event.data = some (w,a,n)) (i : Nat) (hi : i < n) :
    Allowed c w (a + BitVec.ofNat 64 i) := by
  simp only [trace,List.mem_append] at member
  rcases member with ((((first | flags) | bridge) | topic) | tail)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp first
    exact wrap_data e j data i hi
  · obtain ⟨leaf,seen,rfl⟩ := List.mem_map.mp flags
    obtain ⟨_,ready⟩ := prefix_run e
    exact flags_data e ready seen data i hi
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp bridge
    exact wrap_data e j data i hi
  · obtain ⟨leaf,seen,rfl⟩ := List.mem_map.mp topic
    exact topic_data e seen data i hi
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp tail
    exact wrap_data e j data i hi

private theorem trace_agrees (c d : Call) (shared : PublicSame c d)
    (state : c.flagsInput.state = d.flagsInput.state)
    (query : c.flagsInput.query = d.flagsInput.query) : trace c = trace d := by
  have slots (i : Nat) : c.slot i = d.slot i := by simp [Call.slot,Call.frameBase,shared.stack]
  have wrappers : wrapperEvent c = wrapperEvent d := by
    funext j
    unfold wrapperEvent
    simp only [shared.base]
    split <;> simp only [slots,shared.output,shared.topic]
  have flags : PartialFlags.RISCV64.publicTrace (flagsEntry c.base) c.flagsCall =
      PartialFlags.RISCV64.publicTrace (flagsEntry d.base) d.flagsCall := by
    change (PartialFlags.RISCV64.path c.flagsInput).map
      (PartialFlags.RISCV64.projected (flagsEntry c.base) c.flagsInput) =
        (PartialFlags.RISCV64.path d.flagsInput).map
          (PartialFlags.RISCV64.projected (flagsEntry d.base) d.flagsInput)
    have out : c.flagsInput.output = d.flagsInput.output := slots 4
    have common (cap : c.flagsInput.capabilityAddress = d.flagsInput.capabilityAddress)
        (sub : c.flagsInput.subscriptionAddress = d.flagsInput.subscriptionAddress) (i : Fin 27) :
        PartialFlags.RISCV64.projected (flagsEntry c.base) c.flagsInput i =
          PartialFlags.RISCV64.projected (flagsEntry d.base) d.flagsInput i := by
      unfold PartialFlags.RISCV64.projected
      simp only [shared.base,state,query,cap,sub]
      split <;> simp only [out]
    by_cases off : c.flagsInput.enabled = 0#64
    · have other : d.flagsInput.enabled = 0#64 := shared.enabled.mp off
      simp [PartialFlags.RISCV64.path, PartialFlags.RISCV64.projected,
        off, other, shared.base, state, query, out]
    · have other : d.flagsInput.enabled ≠ 0#64 := fun zero => off (shared.enabled.mpr zero)
      obtain ⟨same,cap⟩ := shared.capability off
      have capEq : c.flagsInput.capabilityAddress = d.flagsInput.capabilityAddress := cap
      cases support : PartialFlags.negotiated c.flagsInput.capability
      · have otherSupport : PartialFlags.negotiated d.flagsInput.capability = false := same.symm.trans support
        simp [PartialFlags.RISCV64.path, PartialFlags.RISCV64.projected,
          off, other, support, otherSupport, shared.base, state, query, capEq, out]
      · have otherSupport : PartialFlags.negotiated d.flagsInput.capability = true := same.symm.trans support
        have sub := shared.subscription off support
        rw [show PartialFlags.RISCV64.path c.flagsInput = PartialFlags.RISCV64.path d.flagsInput by
          simp [PartialFlags.RISCV64.path,off,other,support,otherSupport]]
        exact List.map_congr_left (fun i _ => common capEq sub i)
  have topic : TopicAt.RISCV64.trace c.topicCall = TopicAt.RISCV64.trace d.topicCall := by
    unfold TopicAt.RISCV64.trace
    apply List.map_congr_left
    intro j _
    unfold TopicAt.RISCV64.expectedEvent TopicAt.RISCV64.sitePC
    simp only [Call.topicCall, Call.index, TopicAt.RISCV64.Call.tableField,
      shared.base, shared.state, shared.query, slots]
  have flagMap : flagsEvent c = flagsEvent d := by funext event; simp [flagsEvent, shared.base]
  have topicMap : topicEvent c = topicEvent d := by funext event; simp [topicEvent, shared.base]
  simp only [trace, wrappers, flags, topic, flagMap, topicMap]

private theorem reference_verified : ReferenceClaim := by
  intro c p s e
  obtain ⟨t, run, _, _, _, _, status, memory⟩ := invoke e
  exact ⟨t, run.serial, status, memory⟩

private theorem abi_verified : ABIClaim := by
  intro c p s e
  obtain ⟨t, run, stable, pc, sp, link, _, _⟩ := invoke e
  exact ⟨t, run.serial, pc, sp, link, stable.registers⟩

private theorem memorySafety_verified : MemoryClaim := by
  intro c p s e
  obtain ⟨t, run, stable, _, _, _, _, memory⟩ := invoke e
  refine ⟨t, run.serial, stable.memory, all_data e, ?_⟩
  intro a away
  rw [memory]
  exact final_outside c p s a away

private theorem termination_verified : TerminationClaim := by
  intro c p s e
  obtain ⟨t, run, _, pc, _, _, _, _⟩ := invoke e
  refine ⟨t, run.serial, pc, ?_, fun u other => other.unique run.serial⟩
  intro event member hit
  rcases run.serial.code e member with h | h | h
  · exact e.stopOutside.1 (hit ▸ h)
  · exact e.stopOutside.2.1 (hit ▸ h)
  · exact e.stopOutside.2.2 (hit ▸ h)

private theorem concurrency_verified : ConcurrencyClaim := by
  intro c p s e slots length safe
  obtain ⟨t, run, _, pc, _, _, status, memory⟩ := invoke e
  refine ⟨t, run.serial, memory, run.schedule slots length safe, ?_, ?_⟩
  · rw [applyPeerWrites_regs, pc]
  · rw [applyPeerWrites_regs, status]

private theorem publicTrace_verified : PublicTraceClaim := by
  intro c d p q s t e f shared
  obtain ⟨u, run, _⟩ := invoke e
  obtain ⟨v, other, _⟩ := invoke f
  exact ⟨u,v,run.serial,other.serial,trace_agrees c d shared
    (e.stateInput.trans (shared.state.trans f.stateInput.symm))
    (e.queryInput.trans (shared.query.trans f.queryInput.symm))⟩

private theorem disclosure_verified : DisclosureClaim := by
  intro c p s e
  obtain ⟨t, run, stable, _, _, _, status, memory⟩ := invoke e
  exact ⟨t, run.serial, memory, status, stable.registers⟩

private theorem timing_verified : TimingClaim := by
  refine ⟨by decide +kernel, PartialFlags.RISCV64.equal.timing, TopicAt.RISCV64.equal.timing, ?_⟩
  intro c p s e
  obtain ⟨t, run, _⟩ := invoke e
  exact ⟨t, run.serial, trace_bound c⟩

private theorem effects_verified : EffectsClaim := by
  intro c p s e
  obtain ⟨t, run, stable, _⟩ := invoke e
  exact ⟨t, run.serial, stable.tags, stable.output, stable.cycles, stable.choices⟩

theorem equal : Discv5.Baseline.Equal requirements where
  reference := reference_verified
  abi := abi_verified
  memorySafety := memorySafety_verified
  termination := termination_verified
  concurrency := concurrency_verified
  publicTrace := publicTrace_verified
  disclosure := disclosure_verified
  timing := timing_verified
  effects := effects_verified

end Libp2p.SendsPartial.RISCV64
