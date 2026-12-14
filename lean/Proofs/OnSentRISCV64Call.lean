import Proofs.OnSentRISCV64Setup
import Proofs.ConnRISCV64Equal

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (region_contains_offset address_offset applyPeerWrites)

open VarintLength.RISCV64 (patchWord)
open MplexHeader.RISCV64 (mapped_outside_word)

set_option maxRecDepth 1000000
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false

theorem Stable.afterConn {p : Mapping} {s t u : Machine}
    (before : Stable p s t) (after : Conn.RISCV64.Stable p t u) : Stable p s u := by
  refine ⟨?_, after.tags.trans before.tags, after.effects.trans before.effects,
    after.cycles.trans before.cycles, after.choices.trans before.choices,
    before.ordinary.trans after.ordinary⟩
  intro r stable
  have kept : Conn.RISCV64.volatile r = false := by cases r <;> first | rfl | contradiction
  exact (after.registers r kept).trans (before.registers r stable)

theorem frameAlias (c : Call) : c.lookup.descriptor = c.frameBase := by
  change (c.stack - 32) + (-32#64) = c.stack - 64
  rw [BitVec.sub_eq_add_neg c.stack 32, BitVec.sub_eq_add_neg c.stack 64, BitVec.add_assoc]
  rfl

theorem frameToNat {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    c.lookup.stack.toNat = c.stack.toNat - 32 := by
  change (c.stack - (32 : BitVec 64)).toNat = _
  exact BitVec.toNat_sub_of_le (show (32 : BitVec 64) ≤ c.stack from
    (show 32 ≤ c.stack.toNat by have := b.stackFits; omega))

theorem stackBounds {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    32 ≤ c.lookup.stack.toNat ∧ c.lookup.stack.toNat % 16 = 0 := by
  rw [frameToNat b]
  have lower := b.stackFits
  have aligned := b.stackAligned
  omega

theorem nestedFrameContains {c : Call} {a : Address}
    (member : c.lookup.frame.Contains a) : c.frame.Contains a := by
  change c.lookup.descriptor.toNat ≤ a.toNat ∧ a.toNat < c.lookup.descriptor.toNat + 32 at member
  change c.frameBase.toNat ≤ a.toNat ∧ a.toNat < c.frameBase.toNat + 64
  rw [frameAlias] at member
  omega

theorem workTop {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    c.frameBase.toNat = c.stack.toNat - 64 := by
  change (c.stack - (64 : BitVec 64)).toNat = _
  exact BitVec.toNat_sub_of_le (show (64 : BitVec 64) ≤ c.stack from b.stackFits)

theorem resultToNat {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    (c.stackWord 48).toNat = c.stack.toNat - 16 := by
  rw [Call.stackWord, BitVec.toNat_add]
  have lower : c.frameBase.toNat = c.stack.toNat - 64 := workTop b
  rw [lower]
  change (c.stack.toNat - 64 + 48) % 2^64 = _
  have := c.stack.isLt
  have := b.stackFits
  omega

theorem resultContains {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s)
    {a : Address} (member : c.lookup.out.Contains a) : c.frame.Contains a := by
  change (c.stackWord 48).toNat ≤ a.toNat ∧ a.toNat < (c.stackWord 48).toNat + 8 at member
  change c.frameBase.toNat ≤ a.toNat ∧ a.toNat < c.frameBase.toNat + 64
  rw [resultToNat b] at member
  rw [workTop b]
  have := b.stackFits
  omega

theorem resultOutsideFrame {c : Call} {p : Mapping} {s : Machine}
    (b : Entry c p s) : physicalApart p c.lookup.frame c.lookup.out := by
  intro a inFrame d inOut clash
  have separated : a ≠ d := by
    intro same
    subst d
    change c.lookup.descriptor.toNat ≤ a.toNat ∧ a.toNat < c.lookup.descriptor.toNat + 32 at inFrame
    change (c.stackWord 48).toNat ≤ a.toNat ∧ a.toNat < (c.stackWord 48).toNat + 8 at inOut
    rw [frameAlias, workTop b] at inFrame
    rw [resultToNat b] at inOut
    have := b.stackFits
    omega
  exact b.frameInjective a d (nestedFrameContains inFrame) (resultContains b inOut) separated clash

theorem nestedWord {c : Call} {a : Address} (word : c.lookup.frameWord a) : c.frameWord a := by
  rcases word with rfl | rfl | rfl | rfl
  · exact ⟨0, by rw [frameAlias]; change c.frameBase = c.frameBase + 0#64; rw [BitVec.add_zero]⟩
  · exact ⟨1, by rw [frameAlias]; rfl⟩
  · exact ⟨2, by rw [frameAlias]; rfl⟩
  · exact ⟨3, by unfold Conn.RISCV64.Call.returnSlot; rw [frameAlias]; rfl⟩


theorem nestedWrite {c : Call} {p : Mapping} {s : Machine} {a : Address}
    (allowed : c.lookup.frameWord a ∨ a = c.lookup.output) : c.writable p s a := by
  rcases allowed with frame | rfl
  · exact .inl (nestedWord frame)
  · exact .inl ⟨6,rfl⟩

theorem headingRead {c : Call} (valid : Conn.Valid c.extent c.geometry)
    (a : Address) (read : c.lookup.readable a) : c.readable a := by
  have fixed := valid.startAfterHeader
  have bound := valid.inState
  rcases read with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr ⟨1296, by omega, by decide, rfl⟩))
  · exact .inr (.inr (.inr ⟨1304, by omega, by decide, rfl⟩))
  · exact .inl (nestedWord (.inr (.inr (.inr rfl))))
  · exact .inl (nestedWord (.inl rfl))
  · exact .inl (nestedWord (.inr (.inl rfl)))
  · exact .inl (nestedWord (.inr (.inr (.inl rfl))))
  · exact .inr (.inr (.inr h))

theorem inputNat {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    c.lookup.input.toNat = c.input.toNat + 16 := by
  change (c.input + 16#64).toNat = _
  rw [BitVec.toNat_add]
  have fits : c.input.toNat + 32 ≤ 2^64 := b.argValid
  exact Nat.mod_eq_of_lt (by change c.input.toNat + 16 < 2^64; omega)

theorem inputMember {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s)
    {a : Address} (inside : c.lookup.arg.Contains a) : c.arg.Contains a := by
  change c.lookup.input.toNat ≤ a.toNat ∧ a.toNat < c.lookup.input.toNat + 8 at inside
  change c.input.toNat ≤ a.toNat ∧ a.toNat < c.input.toNat + 32
  rw [inputNat b] at inside
  omega

theorem invocationView {c : Call} {p : Mapping} {s t : Machine}
    (b : Entry c p s) (call : CallReady c p s t) {region : Region}
    (frame : physicalApart p c.frame region) {a : Address} (inRegion : Span region a 8) :
    mappedBytes (p.view t) a 8 = mappedBytes (p.view s) a 8 := by
  have untouched (m : Machine) (v : Address) (i : Fin 8) :
      mappedBytes (p.view (patchWord m (p.physical (c.stackWord ((8 : Nat) * i.val))) v)) a 8 =
        mappedBytes (p.view m) a 8 := by
    apply mapped_outside_word
    intro x hx y hy
    rw [← b.contiguous _ (slot_permitted c p s i) y hy]
    exact (frame _ (frameWordSpan b.frameValid ⟨i,rfl⟩ y hy) _ (inRegion x hx)).symm
  let z := patchWord s (p.physical (c.stackWord 56)) c.returnPC
  let n := patchWord z (p.physical (c.stackWord 32)) c.node
  let d := patchWord n (p.physical (c.stackWord 40)) c.input
  have same : p.view t = p.view d := by
    simp only [Discv5.RISCV64.LinuxRAM.Placement.view, show t.mem = d.mem from call.memory]
  rw [same]
  exact (untouched n c.input 5).trans ((untouched z c.node 4).trans (untouched s c.returnPC 7))

theorem invocationState {c : Call} {p : Mapping} {s t : Machine}
    (b : Entry c p s) (call : CallReady c p s t) {off : Nat} (fits : off + 8 ≤ c.extent) :
    c.wordsAt p t off = c.wordsAt p s off :=
  invocationView b call b.frameState (stateWordSpan b.stateValid fits)

theorem nested_boundary {c : Call} {p : Mapping} {s t : Machine}
    (b : Entry c p s) (call : CallReady c p s t) :
    Conn.RISCV64.Boundary c.lookup p t := by
  have stack := stackBounds b
  have resume : sequential c.base 6 = c.base + BitVec.ofNat 64 16 := by
    change c.base + 12#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have resumeInCode : c.text.Contains (sequential c.base 6) := by
    rw [resume]
    exact region_contains_offset c.text b.textValid 16 (by change 16 < 64; decide)
  refine
    { pc := call.pc
      statePtr := call.state
      inputPtr := call.input
      outputPtr := call.out
      stackPtr := call.sp
      returnPtr := call.link
      textValid := b.lookupValid
      leafTextValid := b.slotValid
      stateValid := b.stateValid
      argValid := ?_
      outValid := ?_
      frameValid := ?_
      stackFits := stack.1
      textEven := b.lookupEven
      leafEven := b.slotEven
      leafTarget := b.slotTarget
      callerTarget := b.resumeTarget
      callerAway := ?_
      stateAligned := b.stateAligned
      inputAligned := aligned_offset _ 16 b.inputAligned (by decide)
      outputAligned := by rw [show c.lookup.output = c.stackWord 48 from rfl, resultToNat b]; have := b.stackAligned; have := b.stackFits; omega
      stackAligned := stack.2
      geometry := b.geometry
      tableWord := ?_
      countWord := ?_
      profile := fun u st => b.profile u (call.stable.afterConn st)
      fetch := fun u st a n size part => b.fetch u (call.stable.afterConn st) a n size (.inr part)
      read := fun u st a allowed => b.read u (call.stable.afterConn st) a (headingRead b.geometry a allowed)
      readUnmasked := fun u st a allowed => b.readUnmasked u (call.stable.afterConn st) a (headingRead b.geometry a allowed)
      dataProfile := fun u st => b.dataProfile u (call.stable.afterConn st)
      write := fun u st a allowed => b.write u (call.stable.afterConn st) a (nestedWrite allowed)
      contiguous := fun a allowed => b.contiguous a (nestedWrite allowed)
      ordinary := fun a allowed => b.ordinary a (nestedWrite allowed)
      frameInjective := fun a d ha hd => b.frameInjective a d (nestedFrameContains ha) (nestedFrameContains hd)
      frameState := fun a ha => b.frameState a (nestedFrameContains ha)
      frameInput := fun a ha d hd => b.frameInput a (nestedFrameContains ha) d (inputMember b hd)
      frameOutput := resultOutsideFrame b
      frameText := fun a ha => b.frameLookup a (nestedFrameContains ha)
      frameLeaf := fun a ha => b.frameSlot a (nestedFrameContains ha)
      outputState := fun a ha => b.frameState a (resultContains b ha)
      outputInput := fun a ha d hd => b.frameInput a (resultContains b ha) d (inputMember b hd)
      outputText := fun a ha => b.frameLookup a (resultContains b ha)
      outputLeaf := fun a ha => b.frameSlot a (resultContains b ha)
      textLeaf := b.lookupSlot }
  · change c.lookup.input.toNat + 8 ≤ 2^64
    rw [inputNat b]
    have : c.input.toNat + 32 ≤ 2^64 := b.argValid
    omega
  · change (c.stackWord 48).toNat + 8 ≤ 2^64
    rw [resultToNat b]
    have := c.stack.isLt
    have := b.stackFits
    omega
  · change c.lookup.descriptor.toNat + 32 ≤ 2^64
    rw [frameAlias]
    have valid := b.frameValid
    change c.frameBase.toNat + 64 ≤ 2^64 at valid
    omega
  · constructor
    · intro h
      exact b.textLookup _ resumeInCode _ h rfl
    · intro h
      exact b.textSlot _ resumeInCode _ h rfl
  · have := b.geometry.startAfterHeader
    have := b.geometry.inState
    exact (invocationState b call (off := 1296) (by omega)).trans b.tableWord
  · have := b.geometry.startAfterHeader
    have := b.geometry.inState
    exact (invocationState b call (off := 1304) (by omega)).trans b.countWord

end Libp2p.OnSent.RISCV64
