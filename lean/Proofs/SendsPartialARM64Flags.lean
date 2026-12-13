import Proofs.SendsPartialARM64Prefix

namespace Libp2p.SendsPartial.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree)

set_option linter.unusedSimpArgs false

private theorem slot_subspan (s : State) (i : StackWord) {a : Addr} :
    Span (slot s i.val) 8 a → Span (frame s) 64 a :=
  subspan (show 8 * i.val + 8 ≤ 64 by have := i.isLt; omega)

private theorem span_fin {base a : Addr} {size : Nat} :
    PartialFlags.ARM64.Contains base size a ↔ Span base size a :=
  ⟨fun ⟨i, h⟩ => ⟨i.val, i.isLt, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

theorem header_bound {base : Addr} {s : State} (e : Entry base s) {n : Nat}
    (h : n ≤ TopicAt.stateHeaderSize) : n ≤ (input s).bytes :=
  Nat.le_trans h e.layout.topicHeader

theorem slotAlignment {base : Addr} {s : State} (e : Entry base s) (i : StackWord) :
    (slot s i.val).toNat % 8 = 0 := by
  rw [slot_nat s i e.stackExtent]
  have := e.stackAligned
  have := e.stackExtent
  omega

theorem slotExtent {base : Addr} {s : State} (e : Entry base s) (i : StackWord) :
    (slot s i.val).toNat + 8 ≤ 2^64 := by
  rw [slot_nat s i e.stackExtent]
  have := i.isLt
  have := s.sp.isLt
  omega

theorem flagsStateView {base : Addr} {s : State}
    (e : Entry base s) :
    let ready := flagsReady base s
    let orig := flagsInput s
    let live := PartialFlags.ARM64.input ready
    orig.enabled = live.enabled ∧
    orig.peer = live.peer ∧ orig.topic = live.topic ∧
    orig.peerTable = live.peerTable ∧ orig.peerCount = live.peerCount ∧
    orig.topicCount = live.topicCount ∧ orig.subscriptionTable = live.subscriptionTable := by
  let readState (n : Nat) (fits : n + 8 ≤ (input s).bytes) :=
    ((spent_agree s 5 e.stateFrame).subspan fits).read64
  let readQuery (n : Nat) (fits : n + 8 ≤ 16) :=
    ((spent_agree s 5 e.queryFrame).subspan fits).read64
  exact ⟨(readState 1216 (header_bound e (by decide))).symm,
    (readQuery 0 (by decide)).symm, (readQuery 8 (by decide)).symm,
    (readState 1328 (header_bound e (by decide))).symm,
    (readState 1336 (header_bound e (by decide))).symm,
    (readState 1352 (header_bound e (by decide))).symm,
    (readState 1360 (header_bound e (by decide))).symm⟩

theorem flagsCapabilityBound {base : Addr} {s : State} (e : Entry base s)
    (active : (flagsInput s).enabled ≠ 0) :
    (flagsInput s).peerTable.toNat + (flagsInput s).peer.toNat * PartialFlags.peerRecordBytes +
      PartialFlags.peerFlagsOffset + 8 ≤ (input s).bytes :=
  PartialFlags.peer_read_fits (e.layout.partialFlags.activeTables active)
    (e.layout.partialFlags.activePeer active)

theorem flagsSubscriptionBound {base : Addr} {s : State} (e : Entry base s)
    (active : (flagsInput s).enabled ≠ 0) :
    (flagsInput s).subscriptionTable.toNat +
      ((flagsInput s).peer.toNat * (flagsInput s).topicCount.toNat + (flagsInput s).topic.toNat) *
      PartialFlags.subscriptionRecordBytes + 8 ≤ (input s).bytes :=
  PartialFlags.subscription_read_fits (e.layout.partialFlags.activeTables active)
    (e.layout.partialFlags.activePeer active) e.layout.topicIndex

theorem flagsCapAddress {base : Addr} {s : State} (e : Entry base s) :
    (flagsInput s).capabilityAddress =
      (PartialFlags.ARM64.input (flagsReady base s)).capabilityAddress := by
  obtain ⟨_, peer, _, offset, _, _, _⟩ := flagsStateView e
  unfold PartialFlags.Input.capabilityAddress
  rw [peer, offset]
  rfl

theorem flagsSubAddress {base : Addr} {s : State} (e : Entry base s) :
    (flagsInput s).subscriptionAddress =
      (PartialFlags.ARM64.input (flagsReady base s)).subscriptionAddress := by
  obtain ⟨_, peer, topic, _, _, count, offset⟩ := flagsStateView e
  unfold PartialFlags.Input.subscriptionAddress
  rw [peer, topic, count, offset]
  rfl

theorem flagsCapability {base : Addr} {s : State} (e : Entry base s)
    (active : (flagsInput s).enabled ≠ 0) :
    (flagsInput s).capability = (PartialFlags.ARM64.input (flagsReady base s)).capability := by
  unfold PartialFlags.Input.capability
  rw [← flagsCapAddress e]
  exact ((spent_agree s 5 e.stateFrame).subspan (flagsCapabilityBound e active)).read64.symm

theorem flagsSubscription {base : Addr} {s : State} (e : Entry base s)
    (active : (flagsInput s).enabled ≠ 0) :
    (flagsInput s).subscription = (PartialFlags.ARM64.input (flagsReady base s)).subscription := by
  unfold PartialFlags.Input.subscription
  rw [← flagsSubAddress e]
  exact ((spent_agree s 5 e.stateFrame).subspan (flagsSubscriptionBound e active)).read64.symm

theorem flagsResult {base : Addr} {s : State} (e : Entry base s) :
    PartialFlags.ARM64.result (flagsReady base s) = (flagsInput s).result := by
  have enabled := (flagsStateView e).1
  unfold PartialFlags.ARM64.result PartialFlags.Input.result
  rw [← enabled]
  by_cases inactive : (flagsInput s).enabled = 0
  · simp [PartialFlags.value, inactive]
  · rw [← flagsCapability e inactive, ← flagsSubscription e inactive]

theorem flagsTrace {base : Addr} {s : State} (e : Entry base s) :
    PartialFlags.ARM64.trace (flagsEntry base) (PartialFlags.ARM64.input (flagsReady base s)) =
      PartialFlags.ARM64.trace (flagsEntry base) (flagsInput s) := by
  let live := PartialFlags.ARM64.input (flagsReady base s)
  let original := flagsInput s
  have state : live.state = original.state := rfl
  have query : live.query = original.query := rfl
  have output : live.output = original.output := rfl
  have projected (i : Nat) :
      PartialFlags.ARM64.projected (flagsEntry base) live i =
        PartialFlags.ARM64.projected (flagsEntry base) original i := by
    simp only [PartialFlags.ARM64.projected, state, query, output,
      show live.capabilityAddress = original.capabilityAddress from (flagsCapAddress e).symm,
      show live.subscriptionAddress = original.subscriptionAddress from (flagsSubAddress e).symm]
  have enabled : original.enabled = live.enabled := (flagsStateView e).1
  have path : PartialFlags.ARM64.path live = PartialFlags.ARM64.path original := by
    unfold PartialFlags.ARM64.path
    rw [← enabled]
    by_cases inactive : original.enabled = 0#64
    · rw [if_pos inactive, if_pos inactive]
    · rw [if_neg inactive, if_neg inactive]
      rw [← show original.capability = live.capability from flagsCapability e inactive]
  change (PartialFlags.ARM64.path live).map _ = (PartialFlags.ARM64.path original).map _
  rw [path]
  exact List.map_congr_left (fun i _ => projected i)

private theorem flags_resume_apart (base : Addr) (i : Fin 24) :
    flagsResume base ≠ PartialFlags.offset (flagsEntry base) (4 * i.val) := by
  intro same
  change base + 24#64 = base - 192#64 + BitVec.ofNat 64 (4 * i.val) at same
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at same
  have cancel := (BitVec.add_right_inj base).mp same
  have moved := congrArg (fun a => 192#64 + a) cancel
  change 192#64 + 24#64 = 192#64 + (-192#64 + BitVec.ofNat 64 (4 * i.val)) at moved
  rw [← BitVec.add_assoc, show (192#64 : Addr) + (-192#64) = 0#64 from rfl,
    BitVec.zero_add] at moved
  have n := congrArg BitVec.toNat moved
  change 216 = (BitVec.ofNat 64 (4 * i.val)).toNat at n
  have bound : 4 * i.val < 2^64 := by have := i.isLt; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at n
  have := i.isLt
  omega

theorem flagsBoundary {base : Addr} {s : State} (e : Entry base s) :
    PartialFlags.ARM64.CallBoundary (flagsEntry base) (flagsReady base s) (input s).bytes := by
  let t := flagsReady base s
  let f := PartialFlags.ARM64.input t
  have sameState : f.state = stateAddr s := rfl
  have sameQuery : f.query = queryAddr s := rfl
  have sameOutput : f.output = slot s 5 := rfl
  have mem : t.mem = spent s 5 := rfl
  obtain ⟨enabled, peer, topic, offset, peerCount, topicCount, subscriptionOffset⟩ := flagsStateView e
  have original := e.layout.partialFlags
  have active (h : f.enabled ≠ 0) : (flagsInput s).enabled ≠ 0 := fun no => h (enabled ▸ no)
  have fromState (off : Nat) (fits : off + 8 ≤ (input s).bytes) :
      t.mem.canRead (PartialFlags.offset (stateAddr s) off) 8 = true :=
    spent_canRead s 5 _ _ (e.stateReadable off 8 fits)
  have fromQuery (off : Nat) (fits : off + 8 ≤ 16) :
      t.mem.canRead (PartialFlags.offset (queryAddr s) off) 8 = true :=
    spent_canRead s 5 _ _ (e.queryReadable off 8 fits)
  have code : PartialFlags.ARM64.HasImage (flagsEntry base) t.mem := by
    intro i
    obtain ⟨aligned, exec, word⟩ := e.flagsImage i
    have separate : Disjoint (flagsEntry base) 96 (frame s) 64 := fun a c m => e.frameFlags a m c
    have equal := (spent_agree s 5 separate).subspan
      (offset := 4 * i.val) (size := 4) (by have : i.val < 24 := i.isLt; omega)
    exact ⟨aligned, equal.canExec.trans exec, equal.read32.trans word⟩
  have retExec := (spent_wrapper e 5 ⟨6, by decide⟩).2.1
  have retAligned := (spent_wrapper e 5 ⟨6, by decide⟩).1
  refine
    { code := code
      codeExtent := e.flagsExtent
      start := rfl
      running := (prefix_status base s 6).trans e.running
      layout := ?_
      readConfig := fromState 1216 (header_bound e (by decide))
      readPeer := fun _ => by simpa [PartialFlags.offset, sameQuery] using fromQuery 0 (by decide)
      readPeerTable := fun _ => fromState 1328 (header_bound e (by decide))
      readCapability := ?_
      readTopic := fun _ _ => fromQuery 8 (by decide)
      readTopicCount := fun _ _ => fromState 1352 (header_bound e (by decide))
      readSubscriptionTable := fun _ _ => fromState 1360 (header_bound e (by decide))
      readSubscription := ?_
      writeResult := (spent_canWrite s 5 _ _).trans (e.stackWritable 5)
      separateCode := ?_
      resultOutsideState := ?_
      resultOutsideQuery := ?_
      resultOutsideReturn := ?_
      returnOutsideLeaf := flags_resume_apart base
      returnExecutable := retExec
      returnAlignment := retAligned
      stackAlignment := ?_ }
  · refine ⟨original.stateAligned, original.queryAligned, slotAlignment e 5,
      original.stateSpan, original.querySpan, slotExtent e 5, original.header, ?_, ?_, ?_⟩
    · intro h
      rw [← peer, ← peerCount]
      exact original.activePeer (active h)
    · intro _ _
      rw [← topic, ← topicCount]
      exact e.layout.topicIndex
    · intro h
      rw [← offset, ← peerCount, ← topicCount, ← subscriptionOffset]
      exact original.activeTables (active h)
  · intro h
    rw [← flagsCapAddress e]
    exact fromState _ (flagsCapabilityBound e (active h))
  · intro h _
    rw [← flagsSubAddress e]
    exact fromState _ (flagsSubscriptionBound e (active h))
  · intro i j k eq
    have frameContains : Span (frame s) 64 (PartialFlags.offset f.output k.val) :=
      slot_subspan s 5 ⟨k.val, k.isLt, rfl⟩
    have codeContains : Span (flagsEntry base) 96 (PartialFlags.offset (flagsEntry base) (4 * i.val) +
        BitVec.ofNat 64 j.val) :=
      ⟨4 * i.val + j.val, by have := i.isLt; have := j.isLt; omega,
        by simp [PartialFlags.offset, BitVec.ofNat_add, BitVec.add_assoc]⟩
    exact e.frameFlags _ frameContains (eq ▸ codeContains)
  · intro k region
    exact e.stateFrame _ (span_fin.mp region) (slot_subspan s 5 ⟨k.val, k.isLt, rfl⟩)
  · intro k region
    exact e.queryFrame _ (span_fin.mp region) (slot_subspan s 5 ⟨k.val, k.isLt, rfl⟩)
  · intro k region
    have frameContains := slot_subspan s 5 ⟨k.val, k.isLt, rfl⟩
    have wrapperContains : Span base 84 (PartialFlags.offset f.output k.val) :=
      subspan (offset := 24) (size := 4) (by decide) (span_fin.mp region)
    exact e.frameImage _ frameContains wrapperContains
  · exact (sp_alignment t).mp (prefix_align base s 6 (by decide) e.stackExtent e.stackAligned)

def flagsMemory (s : State) : Memory := (savedMemory s).write64 (slot s 5) (flagsInput s).result

theorem returnsFlags {base : Addr} {s : State} (e : Entry base s) :
    ∃ t, Retires base ((PartialFlags.ARM64.trace (flagsEntry base) (flagsInput s)).map flagsAccess)
        (flagsReady base s) t ∧
      t.pc = flagsResume base ∧ t.sp = frame s ∧ t.status = s.status ∧
      t.mem = flagsMemory s ∧ t.trace = s.trace ∧
      VarintLength.ARM64.ambient t = VarintLength.ARM64.ambient (s.writeReg64 .sp (frame s)) ∧
      (∀ i : BitVec 5, i ∉ [0#5, 3#5, 4#5, 5#5] →
        t.readReg64 (.gpr i) = (flagsReady base s).readReg64 (.gpr i)) := by
  obtain ⟨t, run, pc, sp, live, _, mem, trace, ambient, regs⟩ := call_flags (flagsBoundary e)
  rw [flagsTrace e] at run
  refine ⟨t, run, pc, sp, live.trans (prefix_status base s 6), ?_, trace, ambient, regs⟩
  rw [mem, flagsResult e]
  rfl

end Libp2p.SendsPartial.ARM64
