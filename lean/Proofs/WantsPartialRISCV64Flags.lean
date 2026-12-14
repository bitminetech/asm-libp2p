import Proofs.WantsPartialRISCV64Setup
import Proofs.PartialFlagsRISCV64Equal
import Proofs.SendsPartialInput

namespace Libp2p.WantsPartial.RISCV64

open Libp2p.SendsPartial (View view_of_reads)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset)
open MplexHeader.RISCV64 (physicalApart)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000

theorem input_word {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    {a : Address} (memory : t.mem = (prefixMemory c p s).mem)
    (r : Region) (separate : physicalApart p c.frame r)
    (within : Span r a 8) : mappedBytes (p.view t) a 8 = c.input.read a := by
  have same (m : Machine) (i : Fin 6) (value : Address) :
      mappedBytes (p.view (patchWord m (p.physical (c.slot i.val)) value)) a 8 =
        mappedBytes (p.view m) a 8 :=
    e.unchanged (slot_permitted c i) value (fun j hj k hk =>
      fun eq => separate _ (slotSpan (e.valid _ (by simp [Call.regions])) i k hk)
        _ (within j hj) eq.symm)
  have view : p.view t = p.view (prefixMemory c p s) := by
    simp only [Placement.view, memory]
  rw [view, prefixMemory]
  exact (same _ 3 _).trans ((same _ 2 _).trans ((same _ 1 _).trans
    ((same _ 0 _).trans (e.snapshot a).symm)))

theorem region_word {r : Region} (valid : r.Valid) (offset : Nat)
    (inside : offset + 8 ≤ r.size) : Span r (r.base + BitVec.ofNat 64 offset) 8 := by
  intro i bound
  rw [address_offset]
  exact region_contains_offset _ valid _ (by omega)

def liveFlags (c : Call) (p : Placement) (s : Machine) : PartialFlags.RISCV64.CallData :=
  ⟨{c.flagsInput with read := fun a => mappedBytes (p.view s) a 8}, c.input.bytes⟩

private theorem flags_layout {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    c.flagsInput.Geometry c.input.bytes := by
  have base := e.layout.partialFlags
  refine {base with outputAligned := ?_, outputSpan := ?_}
  · exact stack_slot c 4 (frame_aligned e.stackAligned e.stackFits)
  · have valid : c.frame.Valid := e.valid c.frame (by simp [Call.regions])
    have bound : c.frameBase.toNat + 48 ≤ 2^64 := valid
    have noWrap : c.frameBase.toNat + 32 < 2^64 := by omega
    change (c.frameBase + 32#64).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add]
    change (c.frameBase.toNat + 32) % (2^64) + 8 ≤ 2^64
    rw [Nat.mod_eq_of_lt noWrap]
    omega

theorem flagsView {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (ready : FlagsReady c p s t) : View c.flagsInput (liveFlags c p t).snapshot := by
  refine view_of_reads (i := c.flagsInput) (j := (liveFlags c p t).snapshot)
    (flags_layout e) e.layout.topicIndex rfl rfl rfl ?_ ?_
  · intro i inside
    have state : c.flagsInput.state = c.state := e.stateInput
    rw [state]
    apply Eq.symm
    exact input_word e ready.memory c.stateRegion (e.framePhysical _ (by simp))
      (region_word (e.valid c.stateRegion (by simp [Call.regions])) i inside)
  · intro i inside
    have query : c.flagsInput.query = c.query := e.queryInput
    rw [query]
    apply Eq.symm
    exact input_word e ready.memory c.queryRegion (e.framePhysical _ (by simp))
      (region_word (e.valid c.queryRegion (by simp [Call.regions])) i inside)

theorem flags_borrow {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (ready : FlagsReady c p s t) {a : Address} {n : Nat}
    (loan : PartialFlags.RISCV64.Borrowed c.state c.query (liveFlags c p t) a n) :
    PartialFlags.RISCV64.Borrowed c.state c.query c.flagsCall a n := by
  have view := flagsView e ready
  have on (h : (liveFlags c p t).snapshot.enabled ≠ 0) : c.flagsInput.enabled ≠ 0 :=
    fun off => h (view.enabled.symm.trans off)
  have capable (h : (liveFlags c p t).snapshot.enabled ≠ 0)
      (bit : PartialFlags.negotiated (liveFlags c p t).snapshot.capability = true) :
      PartialFlags.negotiated c.flagsInput.capability = true := by
    rw [view.capability (on h)]
    exact bit
  cases loan with
  | config => exact .config
  | peer h => exact .peer (on h)
  | peerTable h => exact .peerTable (on h)
  | capability h =>
    rw [← view.capabilityAddr]
    exact .capability (on h)
  | topic h bit => exact .topic (on h) (capable h bit)
  | topicCount h bit => exact .topicCount (on h) (capable h bit)
  | subscriptionTable h bit => exact .subscriptionTable (on h) (capable h bit)
  | subscription h bit =>
    rw [← view.subscriptionAddr]
    exact .subscription (on h) (capable h bit)

theorem FlagStable.lift {p : Placement} {s t : Machine}
    (h : PartialFlags.RISCV64.Stable p s t) : Stable p s t :=
  ⟨fun r keep => h.registers r (by cases r <;> simp_all [volatile, PartialFlags.RISCV64.volatile]),
    h.tags, h.effects, h.cycles, h.choices, h.memory⟩

private theorem flags_return_span {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    Span c.text (flagsResume c.base) 2 := by
  exact code_span c.base (e.valid c.text (by simp [Call.regions])) 16 2 (by decide)

private theorem flags_resume_outside (base : Address) (i : PartialFlags.RISCV64.Site)
    (member : i ∈ PartialFlags.RISCV64.sites) :
    flagsEntry base + BitVec.ofNat 64 i.offset ≠ flagsResume base := by
  have bound : ∀ k ∈ PartialFlags.RISCV64.sites, k.offset < 90 := by decide +kernel
  intro eq
  have reduced : BitVec.ofNat 64 i.offset = 112#64 := by
    unfold flagsEntry flagsResume at eq
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at eq
    have reduced := (BitVec.add_right_inj base).mp eq
    have sum : BitVec.ofNat 64 i.offset + (-96#64) = 16#64 := by
      rw [BitVec.add_comm]
      exact reduced
    exact BitVec.eq_sub_iff_add_eq.mpr sum
  have toNat := congrArg BitVec.toNat reduced
  change i.offset % 2^64 = 112 at toNat
  rw [Nat.mod_eq_of_lt (by have := bound _ member; omega)] at toNat
  have := bound _ member
  omega

theorem flagsBoundary {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (ready : FlagsReady c p s t) :
    PartialFlags.RISCV64.Boundary p t (flagsEntry c.base) c.state c.query
      (c.slot 4) (flagsResume c.base) (liveFlags c p t) := by
  have live := flagsView e ready
  have layout := flags_layout e
  have span := slotSpan (e.valid c.frame (by simp [Call.regions])) 4
  have addressSpan : (⟨c.slot 4,8⟩ : Region).Valid := layout.outputSpan
  have stable (u : Machine) (keep : PartialFlags.RISCV64.Stable p t u) : Stable p s u :=
    ready.stable.trans (FlagStable.lift keep)
  have write : c.writable (c.slot 4) := slot_permitted c 4
  have code := e.valid c.flagsText (by simp [Call.regions])
  have state := e.valid c.stateRegion (by simp [Call.regions])
  have query := e.valid c.queryRegion (by simp [Call.regions])
  refine ⟨live.geometry layout e.layout.topicIndex, e.stateInput, e.queryInput, rfl, fun _ => rfl,
    code, query, addressSpan, ready.loaded.flags, ready.pc, ready.state, ready.query, ready.output,
    ready.link, ⟨c.frameBase, ready.sp, ?_⟩, e.flagsEven, ?_, flags_resume_outside c.base,
    e.queryInput ▸ layout.queryAligned, layout.outputAligned,
    fun u h => e.profile u (stable u h), fun u h a n width fits => e.fetch u (stable u h) a n width (.inr (.inl fits)),
    ?_, ?_, fun u h => e.dataProfile u (stable u h), fun u h => e.write u (stable u h) _ write,
    e.contiguous _ write, e.ordinary _ write, ?_, ?_, ?_, ?_⟩
  · have valid := e.stackFits
    have aligned := e.stackAligned
    change (c.stack - 48#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le valid]
    change (c.stack.toNat - 48) % 16 = 0
    omega
  · apply halfword_aligned_of_toNat
    unfold flagsResume
    rw [BitVec.toNat_add]
    change ((c.base.toNat + 16) % (2^64)) % 2 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have := e.textEven
    omega
  · intro u h a n loan
    have fixed := flags_borrow e ready loan
    have width : n = 8 := by cases fixed <;> rfl
    subst n
    exact e.read u (stable u h) a (.inr (.inr (.inl fixed)))
  · intro u h a n loan
    have fixed := flags_borrow e ready loan
    have width : n = 8 := by cases fixed <;> rfl
    subst n
    exact e.unmasked u (stable u h) a (.inr (.inr (.inl fixed)))
  · intro i hi j hj
    rw [← e.contiguous _ write j hj]
    exact fun eq => e.framePhysical c.flagsText (by simp) _ (span j hj)
      _ (region_contains_offset _ code i hi) eq.symm
  · intro i hi j hj
    rw [← e.contiguous _ write j hj]
    exact fun eq => e.framePhysical c.stateRegion (by simp) _ (span j hj)
      _ (region_contains_offset _ state i hi) eq.symm
  · intro i hi j hj
    rw [← e.contiguous _ write j hj]
    exact fun eq => e.framePhysical c.queryRegion (by simp) _ (span j hj)
      _ (region_contains_offset _ query i hi) eq.symm
  · intro i hi j hj
    rw [← e.contiguous _ write j hj]
    exact fun eq => e.framePhysical c.text (by simp) _ (span j hj) _ (flags_return_span e i hi) eq.symm


theorem flagsTrace {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (ready : FlagsReady c p s t) :
    PartialFlags.RISCV64.publicTrace (flagsEntry c.base) (liveFlags c p t) =
      PartialFlags.RISCV64.publicTrace (flagsEntry c.base) c.flagsCall := by
  have view := flagsView e ready
  have enabled : c.flagsInput.enabled = (liveFlags c p t).snapshot.enabled := view.enabled
  have state : c.flagsInput.state = (liveFlags c p t).snapshot.state := view.state
  have query : c.flagsInput.query = (liveFlags c p t).snapshot.query := view.query
  have output : (liveFlags c p t).snapshot.output = c.flagsInput.output := rfl
  have cap := view.capabilityAddr
  have sub := view.subscriptionAddr
  change (PartialFlags.RISCV64.path (liveFlags c p t).snapshot).map
    (PartialFlags.RISCV64.projected (flagsEntry c.base) (liveFlags c p t).snapshot) =
    (PartialFlags.RISCV64.path c.flagsInput).map
      (PartialFlags.RISCV64.projected (flagsEntry c.base) c.flagsInput)
  have path : PartialFlags.RISCV64.path (liveFlags c p t).snapshot =
      PartialFlags.RISCV64.path c.flagsInput := by
    unfold PartialFlags.RISCV64.path
    rw [← enabled]
    by_cases off : c.flagsInput.enabled = 0
    · simp [off]
    · rw [← view.capability off]
  rw [path]
  apply List.map_congr_left
  intro i member
  unfold PartialFlags.RISCV64.projected
  simp only [← state, ← query, output, ← cap, ← sub]

macro "partialFlagsBorrowSpan" : term => do
  let pre := Lean.Name.num `_private.Proofs.PartialFlagsRISCV64Equal 0
  pure (Lean.mkIdent (pre ++ `Libp2p.PartialFlags.RISCV64.borrowSpan))

private theorem flagsSafe {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (ready : FlagsReady c p s t) {a : Address} (safe : PeerSafe c p a) :
    PartialFlags.RISCV64.PeerSafe p (flagsEntry c.base) c.state c.query
      (c.slot 4) (flagsResume c.base) (liveFlags c p t) a := by
  refine ⟨safe.1, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact safe.2 c.flagsText (by simp [Call.regions]) _
      (region_contains_offset _ (e.valid c.flagsText (by simp [Call.regions])) i hi)
  · intro address width borrow i hi
    have spans := partialFlagsBorrowSpan (flagsBoundary e ready) borrow
    rcases spans with within | within
    · exact safe.2 c.stateRegion (by simp [Call.regions]) _ (within i hi)
    · exact safe.2 c.queryRegion (by simp [Call.regions]) _ (within i hi)
  · intro i hi
    have allowed : c.writable (c.slot 4) := slot_permitted c 4
    rw [← e.contiguous _ allowed i hi]
    exact (safe.2 c.frame (by simp [Call.regions]) _
      (slotSpan (e.valid c.frame (by simp [Call.regions])) 4 i hi)).symm
  · intro i hi
    exact safe.2 c.text (by simp [Call.regions]) _ (flags_return_span e i hi)

private theorem flags_closed {c : Call} {p : Placement} {s t u : Machine}
    (e : Entry c p s) (ready : FlagsReady c p s t) {events : List PartialFlags.RISCV64.Observation}
    (r : PartialFlags.RISCV64.ClosedExecution (flagsEntry c.base) (flagsResume c.base)
      (PartialFlags.RISCV64.PeerSafe p (flagsEntry c.base) c.state c.query
        (c.slot 4) (flagsResume c.base) (liveFlags c p t)) t events u) :
    ClosedRun c p t (events.map (flagsEvent c)) u ∧ u.regs.get? .PC = some (flagsResume c.base) := by
  have localRun : ∀ {a b : Machine} {trace}, PartialFlags.RISCV64.ClosedExecution
      (flagsEntry c.base) (flagsResume c.base)
      (PartialFlags.RISCV64.PeerSafe p (flagsEntry c.base) c.state c.query
        (c.slot 4) (flagsResume c.base) (liveFlags c p t)) a trace b →
      ClosedRun c p a (trace.map (flagsEvent c)) b ∧ b.regs.get? .PC = some (flagsResume c.base) := by
    intro a b trace ran
    induction ran with
    | done endState returned => exact ⟨.done endState, returned⟩
    | next edge _ later =>
      refine ⟨.next (fun writes safe => ?_) later.1, later.2⟩
      obtain ⟨site, member, _, pc, fetched, decoded, retired, bound⟩ :=
        (edge writes (fun w mem => flagsSafe e ready (safe w mem))).site
      rw [bound]
      exact .flags site member pc fetched decoded retired
  exact localRun r

structure FlagsReturned (c : Call) (p : Placement) (s t u : Machine) : Prop where
  ran : ClosedRun c p t ((PartialFlags.RISCV64.publicTrace (flagsEntry c.base) c.flagsCall).map (flagsEvent c)) u
  stable : Stable p s u
  loaded : Loaded c p u
  pc : u.regs.get? .PC = some (flagsResume c.base)
  sp : u.regs.get? .x2 = some c.frameBase
  memory : u.mem = (patchWord (prefixMemory c p s) (p.physical (c.slot 4)) c.flagsInput.result).mem

theorem returnsFlags {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (ready : FlagsReady c p s t) : ∃ u, FlagsReturned c p s t u := by
  have e' := flagsBoundary e ready
  obtain ⟨u, checked, frame, _, mem⟩ := PartialFlags.RISCV64.referenceExecution e'
  have retired := flags_closed e ready checked
  have value := (flagsView e ready).result
  rw [← value] at mem
  have reconstructed : u.mem =
      (patchWord (prefixMemory c p s) (p.physical (c.slot 4)) c.flagsInput.result).mem :=
    mem.trans (VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ ready.memory)
  rw [flagsTrace e ready] at retired
  exact ⟨u, retired.1, ready.stable.trans (FlagStable.lift frame),
    (e.patchLoaded ready.loaded (slot_permitted c 4) c.flagsInput.result).memory mem,
    retired.2, (frame.registers .x2 rfl).trans ready.sp, reconstructed⟩

end Libp2p.WantsPartial.RISCV64
