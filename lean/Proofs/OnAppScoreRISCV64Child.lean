import Proofs.OnAppScoreRISCV64Setup

noncomputable section
namespace Libp2p.OnAppScore.RISCV64

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset)

variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

omit peerPlacement in
def child (c : Call) (p : Mapping) (s : Machine) : Peer.RISCV64.Call :=
  ⟨leaf c.base, c.node, c.input, c.out, c.frame, c.resume, c.extent, c.geometry,
    BitVec.ofNat 64 (Slot.lookup (Peer.slotTable c.geometry) (c.header p s) (c.handle p s))⟩

omit peerPlacement in
theorem childFrameBase (c : Call) (p : Mapping) (s : Machine) :
    (child c p s).frame.base = c.stack.base := by
  change c.sp - 32#64 - 64#64 = c.sp - 96#64
  bv_omega

omit peerPlacement in
theorem childFrameSub {c : Call} {p : Mapping} {s : Machine} {a : Address}
    (inside : (child c p s).frame.Contains a) : c.stack.Contains a := by
  unfold Region.Contains at inside ⊢
  rw [childFrameBase] at inside
  change c.stack.base.toNat ≤ a.toNat ∧ a.toNat < c.stack.base.toNat + 64 at inside
  change c.stack.base.toNat ≤ a.toNat ∧ a.toNat < c.stack.base.toNat + 96
  omega

omit peerPlacement in
theorem childArgSub {c : Call} {p : Mapping} {s : Machine} {a : Address}
    (inside : (child c p s).arg.Contains a) : c.payload.Contains a := by
  change c.input.toNat ≤ a.toNat ∧ a.toNat < c.input.toNat + 8 at inside
  change c.input.toNat ≤ a.toNat ∧ a.toNat < c.input.toNat + 16
  omega

omit peerPlacement in
theorem childFrameWord {c : Call} {p : Mapping} {s : Machine} {a : Address}
    (word : (child c p s).frameWord a) : c.frameWord a := by
  obtain ⟨i,eq⟩ := word
  rw [show (child c p s).descriptor = c.stack.base from childFrameBase c p s] at eq
  exact ⟨⟨i.val, by have := i.isLt; omega⟩,eq⟩

omit peerPlacement in
theorem childWrite {c : Call} {p : Mapping} {s : Machine} {a : Address}
    (word : (child c p s).frameWord a ∨ a = (child c p s).output) : c.frameWord a := by
  rcases word with inside | eq
  · exact childFrameWord inside
  · rw [eq]
    exact frame_word c 2

omit peerPlacement in
theorem childOutSub {c : Call} {p : Mapping} {s : Machine} {a : Address}
    (valid : c.stack.Valid) (inside : (child c p s).out.Contains a) : c.stack.Contains a := by
  have off := frame_offset c 16

  have repr : (child c p s).out.base = c.stack.base + BitVec.ofNat 64 80 := off
  have base : (child c p s).out.base.toNat = c.stack.base.toNat + 80 := by
    rw [repr, BitVec.toNat_add, BitVec.toNat_ofNat]
    have fit : c.stack.base.toNat + 96 ≤ 2^64 := valid
    change (c.stack.base.toNat + 80) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  change (child c p s).out.base.toNat ≤ a.toNat ∧
    a.toNat < (child c p s).out.base.toNat + 8 at inside
  rw [base] at inside
  change c.stack.base.toNat ≤ a.toNat ∧ a.toNat < c.stack.base.toNat + 96
  omega

omit placement peerPlacement in
theorem Stable.ofChild {p : Mapping} {s t : Machine} (st : Peer.RISCV64.Stable p s t) : Stable p s t :=
  ⟨fun r allowed => st.registers r ((Bool.or_eq_false_iff.mp allowed).2),st.tags,st.effects,
    st.cycles,st.choices,st.ordinary⟩

omit placement peerPlacement in
theorem Boundary.keepWord {c : Call} {p : Mapping} {s t : Machine} {reg : Region} {a : Address}
    (onlyStack : Outside p s t [c.stack]) (away : physicalApart p c.stack reg)
    (inside : Span reg a 8) : mappedBytes (p.view t) a 8 = mappedBytes (p.view s) a 8 := by
  apply onlyStack.word_agree
  intro i hi r member
  simp only [List.mem_singleton] at member
  subst r
  rintro ⟨v, valid, equal⟩
  exact away _ valid _ (inside i hi) equal

omit peerPlacement in
theorem childReadable {c : Call} {p : Mapping} {s : Machine} {a : Address}
    (valid : Peer.Valid c.extent c.geometry) (safe : (child c p s).readable a) : c.readable a := by
  rcases safe with input | table | count | frame | state
  · exact .inr (.inl input)
  · exact .inr (.inr (.inr ⟨1328, by have := valid.startAfterHeader; have := valid.inState; omega, by decide, table⟩))
  · exact .inr (.inr (.inr ⟨1336, by have := valid.startAfterHeader; have := valid.inState; omega, by decide, count⟩))
  · exact .inl (childFrameWord frame)
  · exact .inr (.inr (.inr state))

theorem Prepared.header {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (pre : Prepared c p s t) {off : Nat} (fit : off + 8 ≤ c.extent) :
    c.header p t off = c.header p s off :=
  Boundary.keepWord pre.outside b.stackState (byte_span c.state b.stateValid off 8 fit)

theorem Prepared.handle {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (pre : Prepared c p s t) : c.handle p t = c.handle p s := by
  apply Boundary.keepWord pre.outside b.stackPayload
  simpa only [BitVec.add_zero] using byte_span c.payload b.payloadValid 0 8 (by change 8 ≤ 16; decide)

omit peerPlacement in
theorem childGate {c : Call} {p : Mapping} {s : Machine} (table : Peer.Valid c.extent c.geometry)
    (live : (child c p s).raw ≠ 0) :
    ∃ offset, offset + 4 ≤ c.extent ∧ offset % 4 = 0 ∧
      (child c p s).gateAddress = c.node + BitVec.ofNat 64 offset := by
  obtain ⟨_, align, fit, noWrap⟩ := Peer.candidate_bounds table (c.header p s) (c.handle p s) live
  let n := Slot.lookup (Peer.slotTable c.geometry) (c.header p s) (c.handle p s)
  refine ⟨n+4, by omega, by omega,?_⟩
  change c.node + BitVec.ofNat 64 n + 4#64 = _
  exact address_offset c.node n 4

theorem Prepared.selectedHeader {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (pre : Prepared c p s t)
    (indexed : Slot.Handle.index (c.handle p s) < c.geometry.count) :
    c.header p t (Slot.recordOffset (Peer.slotTable c.geometry) (Slot.Handle.index (c.handle p s))) =
    c.header p s (Slot.recordOffset (Peer.slotTable c.geometry) (Slot.Handle.index (c.handle p s))) :=
  pre.header b (Slot.record_range _ (Peer.valid_slot b.geometry) indexed).2.2.1

theorem Prepared.raw {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (pre : Prepared c p s t) :
    (child c p s).raw = Peer.RISCV64.rawResult (child c p s) p t := by
  change BitVec.ofNat 64 (Slot.lookup (Peer.slotTable c.geometry) (c.header p s) (c.handle p s)) =
    BitVec.ofNat 64 (Slot.lookup (Peer.slotTable c.geometry) (c.header p t) (c.handle p t))
  rw [pre.handle b]
  unfold Slot.lookup
  split
  · rename_i indexed
    dsimp only
    rw [pre.selectedHeader b indexed]
  · rfl

theorem Prepared.result {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (pre : Prepared c p s t) :
    Peer.RISCV64.result (child c p s) p t = c.score p s := by
  change BitVec.ofNat 64 (Peer.lookup c.geometry (c.header p t) (c.handle p t)) =
    BitVec.ofNat 64 (Peer.lookup c.geometry (c.header p s) (c.handle p s))
  rw [pre.handle b]
  unfold Peer.lookup
  dsimp only
  split
  · rename_i indexed
    have h := pre.selectedHeader b indexed
    change c.header p t (c.geometry.start + Slot.Handle.index (c.handle p s) * Peer.stride) =
      c.header p s (c.geometry.start + Slot.Handle.index (c.handle p s) * Peer.stride) at h
    rw [h]
  · rfl

omit peerPlacement in
theorem childOutBase {c : Call} {p : Mapping} {s : Machine} (valid : c.stack.Valid) :
    (child c p s).out.base.toNat = c.stack.base.toNat + 80 := by
  rw [show (child c p s).out.base = c.stack.base + BitVec.ofNat 64 80 from frame_offset c 16,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  change (c.stack.base.toNat + 80) % 2^64 = _
  have fit : c.stack.base.toNat + 96 ≤ 2^64 := valid
  exact Nat.mod_eq_of_lt (by omega)

theorem Prepared.boundary {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (pre : Prepared c p s t) : Peer.RISCV64.Boundary (child c p s) p t := by
  have outer (u : Machine) (st : Peer.RISCV64.Stable p t u) : Stable p s u :=
    pre.stable.trans (Stable.ofChild st)
  have first (a : Address) (member : (child c p s).frame.Contains a) : c.stack.Contains a :=
    childFrameSub member
  have second (a : Address) (member : (child c p s).out.Contains a) : c.stack.Contains a :=
    childOutSub b.stackValid member
  have argument (a : Address) (member : (child c p s).arg.Contains a) : c.payload.Contains a :=
    childArgSub member
  have stackValid : (child c p s).frame.Valid := by
    change (child c p s).frame.base.toNat + 64 ≤ 2^64
    rw [childFrameBase]
    have endOk : c.stack.base.toNat + 96 ≤ 2^64 := b.stackValid
    omega
  have fits : 64 ≤ c.frame.toNat := by
    have sp := b.stackFits
    change 64 ≤ (c.sp - 32#64).toNat
    rw [BitVec.toNat_sub]
    change 64 ≤ (2^64 - 32 + c.sp.toNat) % 2^64
    have range := c.sp.isLt
    rw [show 2^64 - 32 + c.sp.toNat = (c.sp.toNat - 32) + 2^64 by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have aligned : c.frame.toNat % 16 = 0 := by
    unfold Call.frame
    rw [BitVec.sub_eq_add_neg]
    have offset : -32#64 = BitVec.ofNat 64 18446744073709551584 := by decide
    rw [offset, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), BitVec.toNat_ofNat, Nat.add_mod, b.stackAligned]
  have tableFit : 1328 + 8 ≤ c.extent := by
    have start := b.geometry.startAfterHeader
    have extent := b.geometry.inState
    omega
  have countFit : 1336 + 8 ≤ c.extent := by
    have start := b.geometry.startAfterHeader
    have extent := b.geometry.inState
    omega
  have retAt : c.text.Contains c.resume := by
    have offset : c.resume = c.base + BitVec.ofNat 64 14 := pc_next _ 5 6 rfl
    rw [offset]
    exact VarintLength.RISCV64.region_contains_offset _ b.textValid 14 (by change 14 < 44; decide)
  refine {
    pc := pre.pc, statePtr := pre.node, inputPtr := pre.input, outputPtr := pre.output
    stackPtr := pre.stack, returnPtr := pre.link
    textValid := b.peerValid, leafTextValid := b.slotValid, stateValid := b.stateValid
    argValid := ?_, outValid := ?_, frameValid := stackValid, stackFits := fits
    textEven := b.peerEven, leafEven := b.slotEven, leafTarget := b.slotTarget
    callerTarget := b.resumeTarget, callerAway := ?_, stateAligned := b.stateAligned
    inputAligned := b.inputAligned, outputAligned := aligned_word b.stackAligned (frame_word c 2)
    stackAligned := aligned, geometry := b.geometry, initialRaw := pre.raw b
    tableWord := (pre.header b tableFit).trans b.tableWord
    countWord := (pre.header b countFit).trans b.countWord
    profile := fun u st => b.profile u (outer u st)
    fetch := fun u st a n sz span => b.fetch u (outer u st) a n sz (.inr span)
    read := fun u st a ok => b.read u (outer u st) a (childReadable b.geometry ok)
    readUnmasked := fun u st a ok => b.readUnmasked u (outer u st) a (childReadable b.geometry ok)
    gateRead := ?_, gateUnmasked := ?_, gateTarget := b.peerGate
    dataProfile := fun u st => b.dataProfile u (outer u st)
    write := fun u st a allowed => b.write u (outer u st) a (.inl (childWrite allowed))
    contiguous := fun a allowed => b.contiguous a (.inl (childWrite allowed))
    ordinary := fun a allowed => b.ordinary a (.inl (childWrite allowed))
    frameInjective := fun a d ha hd => b.stackInjective a d (first a ha) (first d hd)
    frameState := fun a ha => b.stackState a (first a ha)
    frameInput := fun a ha d hd => b.stackPayload a (first a ha) d (argument d hd)
    frameOutput := ?_
    frameText := fun a ha => b.stackPeer a (first a ha)
    frameLeaf := fun a ha => b.stackSlot a (first a ha)
    outputState := fun a ha => b.stackState a (second a ha)
    outputInput := fun a ha d hd => b.stackPayload a (second a ha) d (argument d hd)
    outputText := fun a ha => b.stackPeer a (second a ha)
    outputLeaf := fun a ha => b.stackSlot a (second a ha)
    textLeaf := b.peerSlot
  }
  · change c.input.toNat + 8 ≤ 2^64
    have valid : c.input.toNat + 16 ≤ 2^64 := b.payloadValid
    omega
  · change (child c p s).out.base.toNat + 8 ≤ 2^64
    rw [childOutBase b.stackValid]
    have valid : c.stack.base.toNat + 96 ≤ 2^64 := b.stackValid
    omega
  · exact ⟨fun h => b.textPeer _ retAt _ h rfl,fun h => b.textSlot _ retAt _ h rfl⟩
  · intro u st live
    obtain ⟨i, fits, aligned, address⟩ := childGate b.geometry live
    rw [address]
    exact b.gateRead u (outer u st) i fits aligned
  · intro u st live
    obtain ⟨i, fits, aligned, address⟩ := childGate b.geometry live
    rw [address]
    exact b.gateUnmasked u (outer u st) i fits aligned
  · intro a ha d hd
    apply b.stackInjective a d (first a ha) (second d hd)
    intro eq
    subst d
    change (child c p s).frame.base.toNat ≤ a.toNat ∧ _ at ha
    rw [childFrameBase] at ha
    change c.stack.base.toNat ≤ a.toNat ∧ a.toNat < c.stack.base.toNat + 64 at ha
    change (child c p s).out.base.toNat ≤ a.toNat ∧ _ at hd
    rw [childOutBase b.stackValid] at hd
    omega

end Libp2p.OnAppScore.RISCV64
