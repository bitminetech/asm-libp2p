import Proofs.AppStreamRISCV64Invoke
import Requirements.AppStreamRISCV64Equal
import Proofs.StreamRISCV64Equal

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (region_contains_offset address_offset applyPeerWrites)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]

set_option maxRecDepth 1000000
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false

theorem Stable.afterStream {p : Mapping} {s t u : Machine}
    (before : Stable p s t) (after : Stream.RISCV64.Stable p t u) : Stable p s u := by
  refine ⟨?_, after.tags.trans before.tags, after.effects.trans before.effects,
    after.cycles.trans before.cycles, after.choices.trans before.choices,
    before.ordinary.trans after.ordinary⟩
  intro r stable
  have kept : Stream.RISCV64.volatile r = false := by cases r <;> first | rfl | contradiction
  exact (after.registers r kept).trans (before.registers r stable)

theorem frameAlias (c : Call) : c.streamCall.descriptor = c.wholeFrame.base := by
  change (c.stack - 32) + (-32#64) = c.stack - 64
  rw [BitVec.sub_eq_add_neg c.stack 32, BitVec.sub_eq_add_neg c.stack 64, BitVec.add_assoc]
  rfl

theorem frameToNat {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) :
    c.frameBase.toNat = c.stack.toNat - 32 := by
  change (c.stack - (32 : BitVec 64)).toNat = _
  exact BitVec.toNat_sub_of_le (show (32 : BitVec 64) ≤ c.stack from
    (show 32 ≤ c.stack.toNat by have := b.stackFits; omega))

theorem stackBounds {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) :
    32 ≤ c.frameBase.toNat ∧ c.frameBase.toNat % 16 = 0 := by
  rw [frameToNat b]
  have lower := b.stackFits
  have aligned := b.stackAligned
  omega

theorem nestedFrameContains {c : Call} {a : Address}
    (member : c.streamCall.frame.Contains a) : c.wholeFrame.Contains a := by
  change c.streamCall.descriptor.toNat ≤ a.toNat ∧ a.toNat < c.streamCall.descriptor.toNat + 32 at member
  change c.wholeFrame.base.toNat ≤ a.toNat ∧ a.toNat < c.wholeFrame.base.toNat + 64
  rw [frameAlias] at member
  omega

theorem workTop {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) :
    c.wholeFrame.base.toNat = c.stack.toNat - 64 := by
  change (c.stack - (64 : BitVec 64)).toNat = _
  exact BitVec.toNat_sub_of_le (show (64 : BitVec 64) ≤ c.stack from b.stackFits)

theorem resultToNat {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) :
    (c.slot 16).toNat = c.stack.toNat - 16 := by
  rw [Call.slot, BitVec.toNat_add, frameToNat b]
  change (c.stack.toNat - 32 + 16) % 2^64 = _
  have := c.stack.isLt
  have := b.stackFits
  omega

theorem resultContains {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s)
    {a : Address} (member : c.streamCall.out.Contains a) : c.wholeFrame.Contains a := by
  change (c.slot 16).toNat ≤ a.toNat ∧ a.toNat < (c.slot 16).toNat + 8 at member
  change c.wholeFrame.base.toNat ≤ a.toNat ∧ a.toNat < c.wholeFrame.base.toNat + 64
  rw [resultToNat b] at member
  rw [workTop b]
  have := b.stackFits
  omega

theorem resultOutsideFrame {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) : physicalApart p c.streamCall.frame c.streamCall.out := by
  intro a inFrame d inOut clash
  have separated : a ≠ d := by
    intro same
    subst d
    change c.streamCall.descriptor.toNat ≤ a.toNat ∧ a.toNat < c.streamCall.descriptor.toNat + 32 at inFrame
    change (c.slot 16).toNat ≤ a.toNat ∧ a.toNat < (c.slot 16).toNat + 8 at inOut
    rw [frameAlias, workTop b] at inFrame
    rw [resultToNat b] at inOut
    have := b.stackFits
    omega
  exact b.frameInjective a d (nestedFrameContains inFrame) (resultContains b inOut) separated clash

theorem nestedWord {c : Call} {a : Address} (word : c.streamCall.frameWord a) : c.frameWord a := by
  rcases word with rfl | rfl | rfl | rfl
  · exact ⟨0, by rw [frameAlias]; change c.wholeFrame.base = c.wholeFrame.base + 0#64; rw [BitVec.add_zero]⟩
  · exact ⟨1, by rw [frameAlias]; rfl⟩
  · exact ⟨2, by rw [frameAlias]; rfl⟩
  · exact ⟨3, by unfold Stream.RISCV64.Call.returnSlot; rw [frameAlias]; rfl⟩

theorem nestedWrite {c : Call} {a : Address} (allowed : c.streamCall.frameWord a ∨ a = c.slot 16) :
    c.frameWord a ∨ a = c.output := by
  rcases allowed with frame | rfl
  · exact .inl (nestedWord frame)
  · exact .inl (slotWord c 2)

theorem headingRead {c : Call} (valid : Stream.Valid c.extent c.geometry)
    (a : Address) (read : c.streamCall.readable a) : c.readable a := by
  have fixed := valid.startAfterHeader
  have bound := valid.inState
  rcases read with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact .inl rfl
  · exact .inr (.inr ⟨1312, by omega, by decide, rfl⟩)
  · exact .inr (.inr ⟨1320, by omega, by decide, rfl⟩)
  · exact .inr (.inl (nestedWord (.inr (.inr (.inr rfl)))))
  · exact .inr (.inl (nestedWord (.inl rfl)))
  · exact .inr (.inl (nestedWord (.inr (.inl rfl))))
  · exact .inr (.inl (nestedWord (.inr (.inr (.inl rfl)))))
  · exact .inr (.inr h)

theorem invocationView {c : Call} {p : Mapping} {s t : Machine}
    (_b : Boundary c p s) (call : Invocation c p s t)
    {region : Region} (frame : physicalApart p c.wholeFrame region)
    (out : physicalApart p c.out region) {a : Address} (inRegion : Span region a 8) :
    mappedBytes (p.view t) a 8 = mappedBytes (p.view s) a 8 := by
  apply call.outside.word_agree
  intro i hi r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rintro ⟨v, present, conflict⟩
  rcases member with rfl | rfl
  · exact frame v present _ (inRegion i hi) conflict
  · exact out v present _ (inRegion i hi) conflict

theorem invocationState {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (call : Invocation c p s t) {off : Nat} (fits : off + 8 ≤ c.extent) :
    c.wordAt p t off = c.wordAt p s off := by
  apply invocationView b call b.frameState b.outputState
  intro i hi
  rw [address_offset]
  exact region_contains_offset _ b.stateValid _ (by change off + i < c.extent; omega)

theorem nested_boundary {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (call : Invocation c p s t) :
    Stream.RISCV64.Boundary c.streamCall p t := by
  have stack := stackBounds b
  have resume : sequential c.base 5 = c.base + BitVec.ofNat 64 14 := by
    change c.base + 10#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have resumeInCode : c.text.Contains (sequential c.base 5) := by
    rw [resume]
    exact region_contains_offset c.text b.textValid 14 (by change 14 < 64; decide)
  refine
    { pc := call.pc
      statePtr := call.node
      inputPtr := call.input
      outputPtr := call.output
      stackPtr := call.stack
      returnPtr := call.link
      textValid := b.streamTextValid
      leafTextValid := b.slotTextValid
      stateValid := b.stateValid
      argValid := b.argValid
      outValid := ?_
      frameValid := ?_
      stackFits := stack.1
      textEven := b.streamEven
      leafEven := b.slotEven
      leafTarget := b.slotTarget
      callerTarget := ?_
      callerAway := ?_
      stateAligned := b.stateAligned
      inputAligned := b.inputAligned
      outputAligned := slotAligned c b.stackAligned 2
      stackAligned := stack.2
      geometry := b.geometry
      tableWord := ?_
      countWord := ?_
      profile := fun u st => b.profile u (call.stable.afterStream st)
      fetch := fun u st a n size part => b.fetch u (call.stable.afterStream st) a n size (.inr part)
      read := fun u st a allowed => b.read u (call.stable.afterStream st) a (headingRead b.geometry a allowed)
      readUnmasked := fun u st a allowed => b.readUnmasked u (call.stable.afterStream st) a (headingRead b.geometry a allowed)
      dataProfile := fun u st => b.dataProfile u (call.stable.afterStream st)
      write := fun u st a allowed => b.write u (call.stable.afterStream st) a (nestedWrite allowed)
      contiguous := fun a allowed => b.contiguous a (nestedWrite allowed)
      ordinary := fun a allowed => b.ordinary a (nestedWrite allowed)
      frameInjective := fun a d ha hd => b.frameInjective a d (nestedFrameContains ha) (nestedFrameContains hd)
      frameState := fun a ha => b.frameState a (nestedFrameContains ha)
      frameInput := fun a ha => b.frameInput a (nestedFrameContains ha)
      frameOutput := resultOutsideFrame b
      frameText := fun a ha => b.frameStream a (nestedFrameContains ha)
      frameLeaf := fun a ha => b.frameSlot a (nestedFrameContains ha)
      outputState := fun a ha => b.frameState a (resultContains b ha)
      outputInput := fun a ha => b.frameInput a (resultContains b ha)
      outputText := fun a ha => b.frameStream a (resultContains b ha)
      outputLeaf := fun a ha => b.frameSlot a (resultContains b ha)
      textLeaf := b.streamSlot }
  · change (c.slot 16).toNat + 8 ≤ 2^64
    rw [resultToNat b]
    have := c.stack.isLt
    have := b.stackFits
    omega
  · change c.streamCall.descriptor.toNat + 32 ≤ 2^64
    rw [frameAlias]
    have valid := b.frameValid
    change c.wholeFrame.base.toNat + 64 ≤ 2^64 at valid
    omega
  · change Sail.BitVec.access (sequential c.base 5) 0 = 0#1
    rw [resume]
    exact VarintLength.RISCV64.aligned_offset c.base b.textEven 14 (by decide)
  · constructor
    · intro h
      exact b.textStream _ resumeInCode _ h rfl
    · intro h
      exact b.textSlot _ resumeInCode _ h rfl
  · have := b.geometry.startAfterHeader
    have := b.geometry.inState
    exact (invocationState b call (off := 1312) (by omega)).trans b.tableWord
  · have := b.geometry.startAfterHeader
    have := b.geometry.inState
    exact (invocationState b call (off := 1320) (by omega)).trans b.countWord

theorem invocationHandle {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (call : Invocation c p s t) :
    c.handle p t = c.handle p s := by
  apply invocationView b call b.frameInput b.outputInput
  intro i hi
  exact region_contains_offset c.arg b.argValid i hi

theorem invocationLive {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (call : Invocation c p s t) :
    c.live p t = c.live p s := by
  unfold Call.live
  rw [invocationHandle b call]
  apply lookupLive_congr c.geometry
  intro inRange
  have indexed := b.geometry.inState
  have index : (c.handle p s).toNat % 2^32 < c.geometry.count := inRange
  have size : Stream.stride = 368 := rfl
  rw [size] at indexed ⊢
  apply invocationState b call
  omega

theorem checkedStream {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (call : Invocation c p s t) :
    ∃ u, Stream.RISCV64.ClosedExecution c.streamCall p (Stream.RISCV64.trace c.streamCall p t) t u ∧
      Stable p s u ∧ u.regs.get? .PC = some (sequential c.base 5) ∧
      u.regs.get? .x2 = some c.frameBase ∧
      mappedBytes (p.view u) (c.slot 16) 8 = BitVec.ofNat 64 (c.live p s) ∧
      Outside p t u [c.streamCall.frame, c.streamCall.out] := by
  have nested : Stream.RISCV64.Entry c.streamCall p t :=
    ⟨nested_boundary b call, call.loaded.stream, call.loaded.slot⟩
  obtain ⟨u, ran, stable, pc, _, sp, _, mem, frame⟩ := Stream.RISCV64.traced_execution nested
  change mappedBytes (p.view u) (c.slot 16) 8 = BitVec.ofNat 64 (c.live p t) at mem
  rw [invocationLive b call] at mem
  exact ⟨u, ran, call.stable.afterStream stable, pc, sp, mem, frame⟩


theorem streamPeer {c : Call} {p : Mapping} {s : Machine} {a : Address}
    (b : Boundary c p s) (safe : PeerSafe c p a) :
    Stream.RISCV64.PeerSafe c.streamCall p a := by
  refine ⟨safe.1, ?_⟩
  intro reg member addr inside
  simp only [Stream.RISCV64.Call.loans, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact safe.2 c.streamText (by simp [Call.loans]) addr inside
  · exact safe.2 c.slotText (by simp [Call.loans]) addr inside
  · exact safe.2 c.wholeFrame (by simp [Call.loans]) addr (nestedFrameContains inside)
  · exact safe.2 c.state (by simp [Call.loans]) addr inside
  · exact safe.2 c.arg (by simp [Call.loans]) addr inside
  · exact safe.2 c.wholeFrame (by simp [Call.loans]) addr (resultContains b inside)

theorem nestedBeforeCaller {c : Call} {p : Mapping} {s a z : Machine} {e : Stream.RISCV64.Event}
    (b : Boundary c p s) (checked : Stream.RISCV64.Step c.streamCall e a z) :
    a.regs.get? .PC ≠ some c.caller := by
  cases checked with
  | @wrapper i _ _ _ fetched _ =>
    have bounds := Stream.RISCV64.site_bounds
      (show Stream.RISCV64.siteAt i ∈ Stream.RISCV64.sites from List.getElem_mem i.isLt)
    have inside : c.streamText.Contains (Stream.RISCV64.sitePC c.streamCall.base i) :=
      region_contains_offset _ b.streamTextValid _ (by change (Stream.RISCV64.siteAt i).offset < Stream.RISCV64.executableExtent; omega)
    intro returned
    exact b.callerAway.2.1 (Option.some.inj (fetched.1.symm.trans returned) ▸ inside)
  | leaf _ checked =>
    obtain ⟨site, listed, _, pc, _, _, _, _⟩ := checked.site
    have bounds := (Slot.RISCV64.site_bounds listed).1
    have inside : c.slotText.Contains ((Stream.RISCV64.leafCall c.streamCall).base + BitVec.ofNat 64 site.offset) :=
      region_contains_offset _ b.slotTextValid _ (by change site.offset < Slot.RISCV64.executableExtent; omega)
    intro returned
    exact b.callerAway.2.2 (Option.some.inj (pc.symm.trans returned) ▸ inside)

theorem liftStream {c : Call} {p : Mapping} {s a z u : Machine}
    {events : List Stream.RISCV64.Event} {tail : List Event}
    (b : Boundary c p s) (ran : Stream.RISCV64.ClosedExecution c.streamCall p events a z)
    (after : ClosedExecution c p tail z u) :
    ClosedExecution c p (events.map Event.stream ++ tail) a u := by
  induction ran with
  | done => exact after
  | step single rest ih =>
    refine .step (fun writes permit => ?_) (ih after)
    have actual := single writes (fun w member => streamPeer b (permit w member))
    exact .stream (nestedBeforeCaller b actual) actual

theorem invocationTrace {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (call : Invocation c p s t) :
    Stream.RISCV64.trace c.streamCall p s = Stream.RISCV64.trace c.streamCall p t := by
  have handle : (Stream.RISCV64.leafCall c.streamCall).handle p s =
      (Stream.RISCV64.leafCall c.streamCall).handle p t := (invocationHandle b call).symm
  have header (inside : Slot.low32 ((Stream.RISCV64.leafCall c.streamCall).handle p s) <
      Slot.countWord (Stream.RISCV64.leafCall c.streamCall).table) :
      (Stream.RISCV64.leafCall c.streamCall).header p s =
        (Stream.RISCV64.leafCall c.streamCall).header p t := by
    let slot := Stream.RISCV64.leafCall c.streamCall
    obtain ⟨off, fit, _, offset⟩ :=
      Slot.indexed_offset slot.table (Stream.valid_slot b.geometry) (slot.handle p s) inside
    change Slot.RISCV64.Call.header slot p s = Slot.RISCV64.Call.header slot p t
    unfold Slot.RISCV64.Call.header
    rw [← handle]
    change mappedBytes (p.view s) (slot.state + Slot.offsetWord slot.table (slot.handle p s)) 8 =
      mappedBytes (p.view t) (slot.state + Slot.offsetWord slot.table (slot.handle p s)) 8
    rw [offset]
    exact (invocationState b call (off := off) fit).symm
  rw [Stream.RISCV64.trace, Stream.RISCV64.trace, Stream.RISCV64.leafTrace_eq handle header]

theorem nestedSaved {c : Call} {p : Mapping} {s t u : Machine}
    (b : Boundary c p s) (frame : Outside p t u [c.streamCall.frame, c.streamCall.out])
    (i : Fin 4) (notResult : i ≠ 2) :
    mappedBytes (p.view u) (c.slot (i.val * 8)) 8 = mappedBytes (p.view t) (c.slot (i.val * 8)) 8 := by
  apply frame.word_agree
  intro j hj reg member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rintro ⟨other, inside, eq⟩
  have word := b.frameSpan (slotWord c i) j hj
  rcases member with rfl | rfl
  · apply b.frameInjective _ _ (nestedFrameContains inside) word _ eq
    intro same
    change c.streamCall.descriptor.toNat ≤ other.toNat ∧
      other.toNat < c.streamCall.descriptor.toNat + 32 at inside
    rw [frameAlias, workTop b] at inside
    have reserved : (c.slot (i.val * 8) + BitVec.ofNat 64 j).toNat =
        c.stack.toNat - 32 + i.val * 8 + j := by
      rw [Call.slot, address_offset, BitVec.toNat_add, frameToNat b]
      have := b.stackFits
      have := c.stack.isLt
      have := i.isLt
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : i.val * 8 + j < 2^64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [same, reserved] at inside
    have := b.stackFits
    omega
  · have inFrame := resultContains b inside
    change (c.slot 16).toNat ≤ other.toNat ∧ other.toNat < (c.slot 16).toNat + 8 at inside
    rw [resultToNat b] at inside
    let index := other.toNat - (c.stack.toNat - 16)
    have small : index < 8 := by dsimp [index]; omega
    have equal : other = c.slot 16 + BitVec.ofNat 64 index := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, resultToNat b, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : index < 2^64), Nat.mod_eq_of_lt (by omega)]
      dsimp [index]
      omega
    have phys := b.contiguous (c.slot 16) (.inl (slotWord c 2)) index small
    exact slotsApart b notResult j hj index small (eq.symm.trans (equal ▸ phys))

end Libp2p.AppStream.RISCV64
