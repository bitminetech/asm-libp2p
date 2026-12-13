import Proofs.SendsPartialRISCV64Bridge
import Proofs.TopicAtRISCV64Equal

namespace Libp2p.SendsPartial.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000

def topicOffset (c : Call) : Address :=
  BitVec.ofNat 64 (TopicAt.slotOffset c.input.topicTable.toNat c.input.topic.toNat)

theorem topic_link_span {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    Span c.text (topicResume c.base) 2 :=
  code_span c.base (e.valid c.text (by simp [Call.regions])) 28 2 (by decide)

private theorem topic_resume_outside (base : Address) (i : TopicAt.RISCV64.Site)
    (member : i ∈ TopicAt.RISCV64.sites) :
    topicEntry base + BitVec.ofNat 64 i.offset ≠ topicResume base := by
  have bound : ∀ k ∈ TopicAt.RISCV64.sites, k.offset < 24 := by decide +kernel
  intro eq
  have reduced : BitVec.ofNat 64 i.offset = 16412#64 := by
    unfold topicEntry topicResume at eq
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at eq
    have moved := (BitVec.add_right_inj base).mp eq
    have sum : BitVec.ofNat 64 i.offset + (-16432#64) = 28#64 := by
      rw [BitVec.add_comm]
      exact moved
    exact BitVec.eq_sub_iff_add_eq.mpr sum
  have toNat := congrArg BitVec.toNat reduced
  change i.offset % 2^64 = 16412 at toNat
  rw [Nat.mod_eq_of_lt (by have := bound _ member; omega)] at toNat
  have := bound _ member
  omega

theorem topicStateWord {c : Call} {p : Placement} {s t u : Machine} (e : Entry c p s)
    (ready : TopicReady c p s t u) (i : Nat) (inside : i + 8 ≤ c.input.bytes) :
    mappedBytes (p.view u) (c.state + BitVec.ofNat 64 i) 8 =
      c.input.read (c.state + BitVec.ofNat 64 i) :=
  flags_word e ready.memory c.stateRegion (e.framePhysical _ (by simp))
    (region_word (e.valid c.stateRegion (by simp [Call.regions])) i inside)

theorem topicIndexWord {c : Call} {p : Placement} {s t u : Machine} (e : Entry c p s)
    (ready : TopicReady c p s t u) :
    TopicAt.RISCV64.Call.index c.topicCall p u = c.input.topic := by
  unfold TopicAt.RISCV64.Call.index TopicAt.RISCV64.word
  change mappedBytes (p.view u) (c.query + 8#64) 8 = c.input.topic
  have h := flags_word e ready.memory c.queryRegion (e.framePhysical _ (by simp))
    (region_word (r := c.queryRegion) (e.valid c.queryRegion (by simp [Call.regions])) 8 (by simp [Call.queryRegion]))
  unfold PartialFlags.Input.topic PartialFlags.offset
  rw [e.queryInput]
  exact h

theorem topicStartWord {c : Call} {p : Placement} {s t u : Machine} (e : Entry c p s)
    (ready : TopicReady c p s t u) :
    TopicAt.RISCV64.Call.start c.topicCall p u = c.input.topicTable := by
  have header : 2008 ≤ c.input.bytes := e.layout.topicHeader
  unfold TopicAt.RISCV64.Call.start TopicAt.RISCV64.Call.tableField TopicAt.RISCV64.word Input.topicTable PartialFlags.offset
  rw [e.stateInput]
  exact topicStateWord e ready _ (Nat.le_trans (by decide) header)

theorem topicCountWord {c : Call} {p : Placement} {s t u : Machine} (e : Entry c p s)
    (ready : TopicReady c p s t u) :
    TopicAt.RISCV64.Call.count c.topicCall p u = c.input.topicCount.toNat := by
  have header : 2008 ≤ c.input.bytes := e.layout.topicHeader
  unfold TopicAt.RISCV64.Call.count TopicAt.RISCV64.Call.tableField TopicAt.RISCV64.word
    PartialFlags.Input.topicCount PartialFlags.offset
  change (mappedBytes (p.view u) (c.state + BitVec.ofNat 64 1344 + BitVec.ofNat 64 8) 8).toNat = _
  rw [e.stateInput, address_offset]
  exact congrArg BitVec.toNat (topicStateWord e ready 1352 (Nat.le_trans (by decide) header))

theorem topicReadableSpan {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    {a : Address} (reads : TopicAt.RISCV64.Readable c.topicCall a) :
    Span c.queryRegion a 8 ∨ Span c.stateRegion a 8 := by
  rcases reads with rfl | rfl
  · exact .inl (region_word (e.valid c.queryRegion (by simp [Call.regions])) 8 (by simp [Call.queryRegion]))
  · have header : 2008 ≤ c.input.bytes := e.layout.topicHeader
    exact .inr (region_word (e.valid c.stateRegion (by simp [Call.regions]))
      TopicAt.topicOffsetField (Nat.le_trans (by decide) header))

theorem TopicStable.lift {p : Placement} {s t : Machine} (h : TopicAt.RISCV64.Stable p s t) : Stable p s t :=
  ⟨fun r keep => h.1.registers r (by cases r <;> simp_all [volatile, TopicAt.RISCV64.volatile]),
    h.1.tags,h.1.effects,h.1.cycles,h.1.choices,h.2⟩

theorem topicBoundary {c : Call} {p : Placement} {s t u : Machine} (e : Entry c p s)
    (ready : TopicReady c p s t u) : TopicAt.RISCV64.Boundary c.topicCall p u := by
  have i := topicIndexWord e ready
  have b := topicStartWord e ready
  have n := topicCountWord e ready
  have stable (m : Machine) (h : TopicAt.RISCV64.Stable p u m) : Stable p s m :=
    ready.stable.trans (TopicStable.lift h)
  have code := e.valid c.topicText (by simp [Call.regions])
  have state := e.valid c.stateRegion (by simp [Call.regions])
  have query := e.valid c.queryRegion (by simp [Call.regions])
  have out : c.writable (c.slot 5) := slot_permitted c 5
  have span := slotSpan (e.valid c.frame (by simp [Call.regions])) 5
  have layout := e.layout.partialFlags
  have header : 2008 ≤ c.input.bytes := e.layout.topicHeader
  have stackValid := e.valid c.frame (by simp [Call.regions])
  have outputValid : (⟨c.slot 5,8⟩ : Region).Valid := by
    change (c.frameBase + 40#64).toNat + 8 ≤ 2^64
    have lim : c.frameBase.toNat + 48 ≤ 2^64 := stackValid
    rw [BitVec.toNat_add]
    change (c.frameBase.toNat + 40) % 2^64 + 8 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega : c.frameBase.toNat + 40 < 2^64)]
    omega
  refine ⟨?_, ?_, ?_, code, state, e.stateReadable, ?_, outputValid, e.topicEven, ?_,
    topic_resume_outside c.base, (show c.state.toNat % 8 = 0 by rw [← e.stateInput]; exact layout.stateAligned), ?_,
    stack_slot c 5 (frame_aligned e.stackAligned e.stackFits), fun m h => e.profile m (stable m h),
    fun m h a width kind fits => e.fetch m (stable m h) a width kind (.inr (.inr fits)),
    fun m h a reads => e.read m (stable m h) a (.inr (.inr (.inr reads))),
    fun m h a reads => e.unmasked m (stable m h) a (.inr (.inr (.inr reads))),
    fun m h => e.dataProfile m (stable m h), fun m h => e.write m (stable m h) _ out,
    e.contiguous _ out, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b,n]
    exact e.layout.topics
  · change (mappedBytes (p.view u) c.state 8).toNat = _
    have value := topicStateWord e ready 0 (by omega)
    change mappedBytes (p.view u) (c.state + 0#64) 8 = _ at value
    rw [BitVec.add_zero] at value
    rw [value, e.snapshot]
    exact e.sizeWord
  · rw [i,n]
    exact e.layout.topicIndex
  · have extent : c.query.toNat + 16 ≤ 2^64 := query
    change (c.query + 8#64).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add]
    change (c.query.toNat + 8) % 2^64 + 8 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega : c.query.toNat + 8 < 2^64)]
    omega
  · apply halfword_aligned_of_toNat
    change (c.base + 28#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    change ((c.base.toNat + 28) % 2^64) % 2 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have := e.textEven
    omega
  · exact aligned_offset c.query 8 (e.queryInput ▸ layout.queryAligned) (by decide)
  · intro j hj
    change p.ordinary (p.physical (c.slot 5) + BitVec.ofNat 64 j)
    rw [← e.contiguous _ out j hj]
    exact e.ordinary _ out j hj
  · intro j hj k hk
    change _ ≠ p.physical (c.slot 5) + BitVec.ofNat 64 k
    rw [← e.contiguous _ out k hk]
    exact fun eq => e.framePhysical c.topicText (by simp) _ (span k hk)
      _ (region_contains_offset _ code j hj) eq.symm
  · intro a reads j hj k hk
    change _ ≠ p.physical (c.slot 5) + BitVec.ofNat 64 k
    rw [← e.contiguous _ out k hk]
    intro eq
    rcases topicReadableSpan e reads with h | h
    · exact e.framePhysical c.queryRegion (by simp) _ (span k hk) _ (h j hj) eq.symm
    · exact e.framePhysical c.stateRegion (by simp) _ (span k hk) _ (h j hj) eq.symm
  · intro j hj k hk
    change _ ≠ p.physical (c.slot 5) + BitVec.ofNat 64 k
    rw [← e.contiguous _ out k hk]
    exact fun eq => e.framePhysical c.stateRegion (by simp) _ (span k hk)
      _ (region_contains_offset _ state j hj) eq.symm
  · intro j hj k hk
    change _ ≠ p.physical (c.slot 5) + BitVec.ofNat 64 k
    rw [← e.contiguous _ out k hk]
    exact fun eq => e.framePhysical c.text (by simp) _ (span k hk) _ (topic_link_span e j hj) eq.symm

private theorem topicSafe {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    {a : Address} (safe : PeerSafe c p a) : TopicAt.RISCV64.PeerSafe c.topicCall p a := by
  refine ⟨safe.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact safe.2 c.topicText (by simp [Call.regions]) _
      (region_contains_offset _ (e.valid c.topicText (by simp [Call.regions])) i hi)
  · intro x reads i hi
    rcases topicReadableSpan e reads with q | x
    · exact safe.2 c.queryRegion (by simp [Call.regions]) _ (q i hi)
    · exact safe.2 c.stateRegion (by simp [Call.regions]) _ (x i hi)
  · intro i hi
    have out : c.writable (c.slot 5) := slot_permitted c 5
    change a ≠ p.physical (c.slot 5) + BitVec.ofNat 64 i
    rw [← e.contiguous _ out i hi]
    exact (safe.2 c.frame (by simp [Call.regions]) _
      (slotSpan (e.valid c.frame (by simp [Call.regions])) 5 i hi)).symm
  · intro i hi
    exact safe.2 c.text (by simp [Call.regions]) _ (topic_link_span e i hi)
  · intro i hi
    exact safe.2 c.stateRegion (by simp [Call.regions]) _
      (region_contains_offset _ (e.valid c.stateRegion (by simp [Call.regions])) i hi)

private theorem topic_closed {c : Call} {p : Placement} {s t u : Machine}
    (e : Entry c p s) {events : List TopicAt.RISCV64.Observation}
    (r : TopicAt.RISCV64.ClosedExecution (topicEntry c.base) (topicResume c.base)
      (TopicAt.RISCV64.PeerSafe c.topicCall p) t events u) :
    ClosedRun c p t (events.map (topicEvent c)) u ∧ u.regs.get? .PC = some (topicResume c.base) := by
  induction r with
  | done endState returned => exact ⟨.done endState, returned⟩
  | next edge _ later =>
    exact ⟨.next (fun writes safe => .topic (edge writes (fun w mem => topicSafe e (safe w mem)))) later.1, later.2⟩

def topicMem (c : Call) (p : Placement) (s : Machine) : Machine :=
  patchWord (flagsMem c p s) (p.physical (c.slot 5)) (topicOffset c)

structure TopicReturned (c : Call) (p : Placement) (s t u : Machine) : Prop where
  ran : ClosedRun c p t ((TopicAt.RISCV64.trace c.topicCall).map (topicEvent c)) u
  stable : Stable p s u
  loaded : Loaded c p u
  pc : u.regs.get? .PC = some (topicResume c.base)
  sp : u.regs.get? .x2 = some c.frameBase
  memory : u.mem = (topicMem c p s).mem

theorem returnsTopic {c : Call} {p : Placement} {s t u : Machine} (e : Entry c p s)
    (ready : TopicReady c p s t u) : ∃ v, TopicReturned c p s u v := by
  have initial : u.regs.get? .PC = some (TopicAt.RISCV64.sitePC (topicEntry c.base) 0) := by
    simpa [TopicAt.RISCV64.sitePC, TopicAt.RISCV64.siteAt, TopicAt.RISCV64.sites, BitVec.add_zero] using ready.pc
  obtain ⟨v, checked, stable, _, mem⟩ := TopicAt.RISCV64.closed_refinement
    (topicBoundary e ready) ready.loaded.topic initial ready.state ready.query ready.output ready.link
  have ran := topic_closed e checked
  have result : TopicAt.RISCV64.Call.result c.topicCall p u = topicOffset c := by
    unfold TopicAt.RISCV64.Call.result topicOffset
    rw [topicStartWord e ready, topicIndexWord e ready]
  rw [result] at mem
  exact ⟨v, ran.1, ready.stable.trans (TopicStable.lift stable),
    (e.patchLoaded ready.loaded (slot_permitted c 5) (topicOffset c)).memory mem,
    ran.2, (stable.1.registers .x2 rfl).trans ready.sp,
    mem.trans (VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ ready.memory)⟩

end Libp2p.SendsPartial.RISCV64
