import Proofs.FanoutClearTopicRISCV64Invoke
import Proofs.MplexHeaderRISCV64Boundary
import Proofs.PeerTopicAtRISCV64Equal

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (aligned_offset patchWord region_contains_offset)

set_option maxRecDepth 17000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

theorem slotSpan {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (i : Fin 8) :
    Span c.frame (c.slot i.val) 8 := by
  intro j hj
  unfold Call.slot address
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_contains_offset c.frame e.frameValid _ (by change 8 * (Fin.val i)+j < 64; have := i.isLt; omega)

theorem slotDistinct {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (i j : Fin 8) (apart : i ≠ j) :
    ∀ a < 8, ∀ b < 8,
      p.physical (address (c.slot i.val) a) ≠ p.physical (address (c.slot j.val) b) := by
  intro a ha b hb
  apply e.injectiveFrame _ _ (slotSpan e i a ha) (slotSpan e j b hb)
  intro eq
  unfold Call.slot address at eq
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have n := congrArg BitVec.toNat ((BitVec.add_right_inj c.frameBase).mp eq)
  have ai : 8 * (Fin.val i)+a < 2^64 := by have := i.isLt; omega
  have bj : 8 * (Fin.val j)+b < 2^64 := by have := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ai, Nat.mod_eq_of_lt bj] at n
  apply apart
  exact Fin.ext (by omega)

theorem inputWords {c : Call} {p : Mapping} {s t u : Machine} {n : Nat}
    (e : Entry c p s) (call : CallStage c p s t u n) :
    PeerTopicAt.RISCV64.word p u (c.slot 5) = BitVec.ofNat 64 n ∧
    PeerTopicAt.RISCV64.word p u (c.slot 6) = BitVec.ofNat 64 c.request.topic := by
  let a := patchWord t (p.physical (c.slot 5)) (BitVec.ofNat 64 n)
  let b := patchWord a (p.physical (c.slot 6)) (BitVec.ofNat 64 c.request.topic)
  have view : p.view u = p.view b := by simp only [Placement.view, call.memory, b, a]
  have can5 : c.writable (c.slot 5) := Or.inl ⟨5,rfl⟩
  have can6 : c.writable (c.slot 6) := Or.inl ⟨6,rfl⟩
  unfold PeerTopicAt.RISCV64.word
  rw [view]
  exact ⟨(e.unchanged (t := a) can6 _ (slotDistinct e 5 6 (by decide))).trans
      (MplexHeader.RISCV64.mapped_saved_word p t (c.slot 5) _ (e.contiguous _ can5)),
    MplexHeader.RISCV64.mapped_saved_word p a (c.slot 6) _ (e.contiguous _ can6)⟩

theorem setupKeepsState {c : Call} {p : Mapping} {s t u : Machine} {n : Nat}
    (e : Entry c p s) (call : CallStage c p s t u n)
    (offset : Nat) (fit : offset + 8 ≤ c.request.bytes) :
    PeerTopicAt.RISCV64.word p u (address c.request.state offset) =
      PeerTopicAt.RISCV64.word p t (address c.request.state offset) := by
  let a := patchWord t (p.physical (c.slot 5)) (BitVec.ofNat 64 n)
  let b := patchWord a (p.physical (c.slot 6)) (BitVec.ofNat 64 c.request.topic)
  have view : p.view u = p.view b := by simp only [Placement.view, call.memory, b, a]
  have apart (i : Fin 8) (j : Nat) (hj : j < 8) (k : Nat) (hk : k < 8) :
      p.physical (address c.request.state offset + BitVec.ofNat 64 j) ≠
        p.physical (c.slot i.val + BitVec.ofNat 64 k) := by
    have state : c.state.Contains (address c.request.state offset + BitVec.ofNat 64 j) := by
      unfold address
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact region_contains_offset c.state e.geometry.stateSpan _ (by change offset+j < c.request.bytes; omega)
    exact (e.frameState _ (slotSpan e i k hk) _ state).symm
  unfold PeerTopicAt.RISCV64.word
  rw [view]
  exact (e.unchanged (t := a) (Or.inl ⟨6,rfl⟩) _ (apart 6)).trans
    (e.unchanged (t := t) (Or.inl ⟨5,rfl⟩) _ (apart 5))

theorem extendLeaf {p : Mapping} {s u t : Machine}
    (before : Stable p s u) (during : PeerTopicAt.RISCV64.Stable p u t) :
    Stable p s t := by
  refine before.trans ⟨?_,during.1.tags,during.1.effects,during.1.cycles,during.1.choices,during.2⟩
  intro r untouched
  apply during.1.registers
  cases r <;> simp_all [volatile, PeerTopicAt.RISCV64.volatile]

structure LeafInput (c : Call) (p : Mapping) (t : Machine) : Prop where
  size : PeerTopicAt.RISCV64.word p t c.request.state = c.request.read c.request.state
  count : PeerTopicAt.RISCV64.word p t (address c.request.state peerCountField) =
    c.request.read (address c.request.state peerCountField)
  topics : PeerTopicAt.RISCV64.word p t (address c.request.state PeerTopicAt.topicCountField) =
    c.request.read (address c.request.state PeerTopicAt.topicCountField)
  table : PeerTopicAt.RISCV64.word p t (address c.request.state PeerTopicAt.peerTopicOffsetField) =
    c.request.read (address c.request.state PeerTopicAt.peerTopicOffsetField)

private theorem stateField {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (i : Nat)
    (small : i < 2008) : c.state.Contains (address c.request.state i) := by
  have table := e.geometry.peerTopicLayout.tableFits
  have off := e.geometry.peerTopicLayout.offsetAfterHeader
  change 2008 ≤ c.request.peerTopicTable at off
  exact region_contains_offset c.state e.geometry.stateSpan i (by change i < c.request.bytes; omega)

theorem certifyLeaf {c : Call} {p : Mapping} {s t u : Machine} {n : Nat}
    (e : Entry c p s) (ready : CallStage c p s t u n) (data : LeafInput c p u)
    (stack : u.regs.get? .x2 = some c.frameBase) (valid : n < c.request.peers) :
    PeerTopicAt.RISCV64.Entry c.peerTopic p u := by
  let leafCall := c.peerTopic
  obtain ⟨index,topic⟩ := inputWords e ready
  have count : leafCall.peerCount p u = c.request.peers := congrArg BitVec.toNat data.count
  have topics : (leafCall.count p u).toNat = c.request.topics := congrArg BitVec.toNat data.topics
  have table : (leafCall.start p u).toNat = c.request.peerTopicTable := congrArg BitVec.toNat data.table
  have small : n < 2^64 := by have := BitVec.isLt (c.request.read (address c.request.state peerCountField)); exact Nat.lt_trans valid this
  have topicSmall : c.request.topic < 2^64 := BitVec.isLt _
  have writable : c.writable (c.slot 7) := Or.inl ⟨7,rfl⟩
  have spAlign : c.frameBase.toNat % 16 = 0 := by
    have fit := e.stackFits
    have align := e.stackAligned
    change (c.stack - 64#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le (show 64#64 ≤ c.stack from fit), show (64#64).toNat = 64 from rfl]
    omega
  have kept (v : Machine) (stable : PeerTopicAt.RISCV64.Stable p u v) :
      Stable p s v := extendLeaf ready.stable stable
  have slotNext : c.slot 5 + 8#64 = c.slot 6 := by
    unfold Call.slot address
    rw [BitVec.add_assoc]
    rfl
  have readers (a : Address) (h : PeerTopicAt.RISCV64.Readable leafCall a) : c.readable a := by
    rcases h with rfl | eq | eq | eq
    · exact Or.inl (Or.inl ⟨5,rfl⟩)
    · rw [show a = c.slot 6 from eq.trans slotNext]
      exact Or.inl (Or.inl ⟨6,rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl eq))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr eq))))
  have insideResume : Span c.text (resume c.base) 2 :=
    code_span c.base e.textValid 48 2 (by decide)
  have returnOutside : ∀ site ∈ PeerTopicAt.RISCV64.sites,
      leaf c.base + BitVec.ofNat 64 site.offset ≠ resume c.base := by
    intro site member eq
    have fit := (PeerTopicAt.RISCV64.site_bounds member).1
    have h1 : c.text.Contains (resume c.base) := by simpa using insideResume 0 (by decide)
    have h2 : c.leafText.Contains (leaf c.base + BitVec.ofNat 64 site.offset) := by
      have bound : site.offset < c.leafText.size := by
        change site.offset < PeerTopicAt.RISCV64.executableExtent
        omega
      exact region_contains_offset c.leafText e.leafValid site.offset bound
    exact e.textLeaf _ h1 _ h2 (congrArg p.physical eq.symm)
  have physicalOutput (j : Nat) (fit : j < 8) :
      p.physical (c.slot 7 + BitVec.ofNat 64 j) = p.physical (c.slot 7) + BitVec.ofNat 64 j :=
    e.contiguous _ writable _ fit
  have entryPC : u.regs.get? .PC = some (PeerTopicAt.RISCV64.sitePC leafCall.base 0) := by
    change u.regs.get? .PC = some (leaf c.base + 0#64)
    rw [BitVec.add_zero]
    exact ready.pc
  refine ⟨?_, ready.loaded.leaf, e.resumeExecutable, entryPC, ready.nodeArg,
    ready.indexArg, ready.offsetArg, ⟨c.frameBase, stack, spAlign⟩, ready.link⟩
  refine {
    layout := by rw [table, count, topics]; exact e.geometry.peerTopicLayout
    sizeWord := congrArg BitVec.toNat data.size
    peerValid := by rw [count]; change (PeerTopicAt.RISCV64.word p u (c.slot 5)).toNat < _; rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; exact valid
    topicValid := by rw [topics]; change (PeerTopicAt.RISCV64.word p u (c.slot 5 + 8#64)).toNat < _; rw [slotNext, topic, BitVec.toNat_ofNat, Nat.mod_eq_of_lt topicSmall]; exact e.geometry.topicValid
    codeValid := e.leafValid
    stateValid := e.geometry.stateSpan
    stateReadable := e.stateReadable
    inputValid := ?_
    outputValid := ?_
    even := e.leafEven
    returnEven := aligned_offset c.base e.textEven 48 (by decide)
    returnOutside := returnOutside
    stateAligned := e.geometry.stateAligned
    inputAligned := slotAligned e 5
    outputAligned := slotAligned e 7
    profile := fun v h => ⟨(e.profile v (kept v h)).compressed,
      (e.profile v (kept v h)).noLandingPads, e.multiply v (kept v h)⟩
    fetch := fun v h a width sized span => e.fetch v (kept v h) a width sized (.inr span)
    read := fun v h a perm => e.read v (kept v h) a (readers a perm)
    readUnmasked := fun v h a perm => e.unmasked v (kept v h) a (readers a perm)
    dataProfile := fun v h => e.dataProfile v (kept v h)
    write := fun v h => e.write v (kept v h) _ writable
    contiguous := physicalOutput
    ordinaryOutput := e.ordinary _ writable
    separateCode := ?_
    separateReaders := ?_
    separateState := ?_
    separateReturn := ?_ }
  · have frame := e.frameValid
    change c.frameBase.toNat + 64 ≤ 2^64 at frame
    change (c.slot 5).toNat + 16 ≤ 2^64
    unfold Call.slot address
    change (c.frameBase + 40#64).toNat + 16 ≤ _
    rw [BitVec.toNat_add]
    simp only [show (40#64).toNat = 40 by rfl, Nat.mod_eq_of_lt (by omega : c.frameBase.toNat+40 < 2^64)]
    omega
  · have frame := e.frameValid
    change c.frameBase.toNat + 64 ≤ 2^64 at frame
    change (c.slot 7).toNat + 8 ≤ 2^64
    unfold Call.slot address
    change (c.frameBase + 56#64).toNat + 8 ≤ _
    rw [BitVec.toNat_add]
    simp only [show (56#64).toNat = 56 by rfl, Nat.mod_eq_of_lt (by omega : c.frameBase.toNat+56 < 2^64)]
    omega
  · intro i hi j hj
    change _ ≠ p.physical (c.slot 7) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    exact (e.frameLeaf _ (slotSpan e 7 j hj) _
      (region_contains_offset c.leafText e.leafValid _ hi)).symm
  · intro a read i hi j hj
    change _ ≠ p.physical (c.slot 7) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    rcases read with rfl | eq | eq | eq
    · exact slotDistinct e 5 7 (by decide) i hi j hj
    · rw [show a = c.slot 6 from eq.trans slotNext]
      exact slotDistinct e 6 7 (by decide) i hi j hj
    · rw [eq]
      change p.physical (address c.request.state PeerTopicAt.topicCountField + BitVec.ofNat 64 i) ≠ _
      unfold address
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (e.frameState _ (slotSpan e 7 j hj) _ (stateField e _ (by unfold PeerTopicAt.topicCountField; omega))).symm
    · rw [eq]
      change p.physical (address c.request.state PeerTopicAt.peerTopicOffsetField + BitVec.ofNat 64 i) ≠ _
      unfold address
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (e.frameState _ (slotSpan e 7 j hj) _ (stateField e _ (by unfold PeerTopicAt.peerTopicOffsetField; omega))).symm
  · intro i hi j hj
    change _ ≠ p.physical (c.slot 7) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    exact (e.frameState _ (slotSpan e 7 j hj) _
      (region_contains_offset c.state e.geometry.stateSpan _ hi)).symm
  · intro i hi j hj
    change _ ≠ p.physical (c.slot 7) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    exact (e.frameText _ (slotSpan e 7 j hj) _ (insideResume i hi)).symm

theorem leafResult {c : Call} {p : Mapping} {s t u : Machine} {n : Nat}
    (e : Entry c p s) (ready : CallStage c p s t u n) (data : LeafInput c p u)
    (valid : n < c.request.peers) :
    c.peerTopic.result p u = BitVec.ofNat 64 (c.request.flagsOffset n) := by
  obtain ⟨index,topic⟩ := inputWords e ready
  have route : c.slot 5 + 8#64 = c.slot 6 := by
    unfold Call.slot address
    rw [BitVec.add_assoc]
    rfl
  have small : n < 2^64 := by
    exact Nat.lt_trans valid (BitVec.isLt (c.request.read (address c.request.state peerCountField)))
  have bounded : c.request.topic < 2^64 := BitVec.isLt _
  unfold PeerTopicAt.RISCV64.Call.result PeerTopicAt.RISCV64.Call.peerIndex
    PeerTopicAt.RISCV64.Call.topicIndex PeerTopicAt.RISCV64.Call.start PeerTopicAt.RISCV64.Call.count
  change BitVec.ofNat 64 (PeerTopicAt.slotOffset
    (PeerTopicAt.RISCV64.word p u (address c.request.state PeerTopicAt.peerTopicOffsetField)).toNat
    (PeerTopicAt.RISCV64.word p u (address c.request.state PeerTopicAt.topicCountField)).toNat
    (PeerTopicAt.RISCV64.word p u (c.slot 5)).toNat
    (PeerTopicAt.RISCV64.word p u (c.slot 5 + 8#64)).toNat) = _
  rw [data.table, data.topics, index, route, topic, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
  rfl

structure Returned (c : Call) (p : Mapping) (s u v : Machine) (n : Nat) : Prop where
  stable : Stable p s v
  loaded : Loaded c p v
  pc : v.regs.get? .PC = some (sitePC c.base 19)
  memory : v.mem = (patchWord u (p.physical (c.slot 7)) (BitVec.ofNat 64 (c.request.flagsOffset n))).mem
  offset : mappedBytes (p.view v) (c.slot 7) 8 = BitVec.ofNat 64 (c.request.flagsOffset n)
  registers : ∀ r : Register, PeerTopicAt.RISCV64.volatile r = false → v.regs.get? r = u.regs.get? r


theorem safeLeaf {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    {a : Address} (safe : PeerSafe c p a) : PeerTopicAt.RISCV64.PeerSafe c.peerTopic p a := by
  have slotNext : c.slot 5 + 8#64 = c.slot 6 := by
    unfold Call.slot address
    rw [BitVec.add_assoc]
    rfl
  have readers (a : Address) (h : PeerTopicAt.RISCV64.Readable c.peerTopic a) : c.readable a := by
    rcases h with rfl | eq | eq | eq
    · exact Or.inl (Or.inl ⟨5,rfl⟩)
    · rw [show a = c.slot 6 from eq.trans slotNext]
      exact Or.inl (Or.inl ⟨6,rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl eq))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr eq))))
  refine ⟨safe.1,?_,?_,?_,?_,?_⟩
  · exact fun i hi => safe.2 c.leafText (by simp [Call.regions]) _
      (region_contains_offset _ e.leafValid i hi)
  · intro addr ha i hi
    obtain ⟨r,mem,span⟩ := e.readableSpan (readers _ ha)
    exact safe.2 r mem _ (span i hi)
  · intro i hi
    have eq := e.contiguous (c.slot 7) (.inl ⟨7,rfl⟩) i hi
    apply Ne.symm
    change address (p.physical (c.slot 7)) i ≠ a
    rw [← eq]
    exact safe.2 c.frame (by simp [Call.regions]) _ (slotSpan e 7 i hi)
  · intro i hi
    exact safe.2 c.text (by simp [Call.regions]) _ (code_span _ e.textValid 48 2 (by decide) i hi)
  · intro i hi
    exact safe.2 c.state (by simp [Call.regions]) _
      (region_contains_offset c.state e.geometry.stateSpan i hi)

theorem closedLeaf {c : Call} {p : Mapping} {s t u : Machine} (e : Entry c p s)
    {events : List PeerTopicAt.RISCV64.Observation}
    (run : PeerTopicAt.RISCV64.ClosedExecution (leaf c.base) (resume c.base)
      (PeerTopicAt.RISCV64.PeerSafe c.peerTopic p) t events u) :
    ClosedRun c p (events.map (observedLeaf (leaf c.base))) t u := by
  induction run with
  | done => exact .done _
  | next edge _ ih =>
    refine .next ?_ ih
    intro writes safe
    exact .peerTopic (edge writes fun w hw => safeLeaf e (safe w hw))

theorem invokeChecked {c : Call} {p : Mapping} {s t u : Machine} {n : Nat}
    (e : Entry c p s) (ready : CallStage c p s t u n) (data : LeafInput c p u)
    (stack : u.regs.get? .x2 = some c.frameBase) (valid : n < c.request.peers) :
    ∃ v, ClosedRun c p (nestedTrace c) u v ∧ Returned c p s u v n := by
  let contract := certifyLeaf e ready data stack valid
  obtain ⟨v, closed, stable, _, memory⟩ := PeerTopicAt.RISCV64.closed_refinement
    contract.boundary contract.loaded contract.pc contract.stateArg contract.indexArg
    contract.outputArg contract.link
  have pc := leafReturns closed.serial
  have run := closedLeaf e closed
  have changed : v.mem = (patchWord u (p.physical (c.slot 7))
      (BitVec.ofNat 64 (c.request.flagsOffset n))).mem := by
    rw [memory, leafResult e ready data valid]
    rfl
  have same : p.view v = p.view (patchWord u (p.physical (c.slot 7))
      (BitVec.ofNat 64 (c.request.flagsOffset n))) := by
    simp only [Placement.view, changed]
  have allowed : c.writable (c.slot 7) := Or.inl ⟨7,rfl⟩
  have image : Loaded c p v := (e.patchLoaded ready.loaded allowed _).memory changed
  have offset : mappedBytes (p.view v) (c.slot 7) 8 = BitVec.ofNat 64 (c.request.flagsOffset n) := by
    rw [same]
    exact MplexHeader.RISCV64.mapped_saved_word p u _ _ (e.contiguous _ allowed)
  exact ⟨v,run,extendLeaf ready.stable stable,image,pc,changed,offset,stable.1.registers⟩

end Libp2p.FanoutClearTopic.RISCV64
