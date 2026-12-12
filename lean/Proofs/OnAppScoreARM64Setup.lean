import Requirements.OnAppScoreARM64
import Proofs.PeerARM64Equal

namespace Libp2p.OnAppScore.ARM64

open Arm64
open Slot.ARM64 (x2 x3 x4 x5)
open MplexHeader (Span Disjoint subspan partition)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (write8_allPerm write8_perm)
open Handle.ARM64 (load store write)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

omit placement peerPlacement in
theorem stack_frame (s : State) : stack s + 80#64 = frame s := by
  simp only [stack, frame]
  bv_omega

omit placement peerPlacement in
theorem frame_pos (s : State) (i : Nat) :
    frame s + BitVec.ofNat 64 i = stack s + BitVec.ofNat 64 (80 + i) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, stack_frame]

omit placement peerPlacement in
theorem stack_child (s : State) : frame s - 80#64 = stack s := by
  have h := stack_frame s
  bv_omega

omit placement peerPlacement in
theorem stack_member (s : State) {a : Val} {offset size : Nat} (fit : offset + size ≤ 48)
    (member : Span (frame s + BitVec.ofNat 64 offset) size a) : Span (stack s) 128 a :=
  subspan (show 80 + offset + size ≤ 128 by omega) (frame_pos s offset ▸ member)

omit placement peerPlacement in
theorem frame_member (s : State) {a : Val} (member : Span (frame s) 48 a) :
    Span (stack s) 128 a := by
  exact stack_member s (offset := 0) (size := 48) (by decide) (by simpa using member)

omit placement peerPlacement in
theorem lower_member (s : State) {a : Val} (member : Span (stack s) 80 a) :
    Span (stack s) 128 a := by
  obtain ⟨i, hi, ptr⟩ := member
  exact ⟨i, by omega, ptr⟩

omit placement peerPlacement in
theorem frame_nat (s : State) (fit : 48 ≤ s.sp.toNat) :
    (frame s).toNat = s.sp.toNat - 48 := by
  rw [frame, BitVec.toNat_sub]
  change (2^64 - 48 + s.sp.toNat) % 2^64 = _
  have h := s.sp.isLt
  omega

omit placement peerPlacement in
theorem write64_perm (m : Memory) (a v b : Val) : (m.write64 a v).perm b = m.perm b := by
  simp only [Memory.write64, write8_perm]

omit placement peerPlacement in
theorem before_perm (s : State) (a : Val) : (before s).perm a = s.mem.perm a := by
  simp only [before, write64_perm]

omit placement peerPlacement in
theorem before_agree (s : State) {a : Val} {size : Nat} (apart : Disjoint a size (frame s) 48) :
    Agree (before s) s.mem a size := by
  unfold before
  have sep (off : Nat) (fit : off + 8 ≤ 48) :
      Disjoint a size (frame s + BitVec.ofNat 64 off) 8 :=
    fun p place word => apart p place (subspan fit word)
  have self : Agree s.mem s.mem a size := fun _ _ => rfl
  exact (((self.write64
    (by simpa using sep 0 (by decide))).write64 (sep 8 (by decide))).write64 (sep 16 (by decide))).write64
      (sep 24 (by decide))

omit placement peerPlacement in
theorem before_read (s : State) (p : Val) (n : Nat) :
    s.mem.canRead p n = true → (before s).canRead p n = true := by
  intro h
  unfold before
  repeat apply MplexHeader.ARM64.Memory.write64_canRead
  exact h

omit placement peerPlacement in
theorem before_write (s : State) (p : Val) (n : Nat) :
    (before s).canWrite p n = s.mem.canWrite p n := by
  simp only [before, Memory.canWrite, Memory.write64, write8_allPerm]

theorem stack_read {base s extent g} (e : Entry base s extent g) (i : Fin 6) :
    s.mem.canRead (frame s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [frame_pos]
  simpa only [Fin.val_mk, Nat.mul_add] using e.stackRead ⟨10 + i.val, by have := i.isLt; omega⟩

theorem stack_write {base s extent g} (e : Entry base s extent g) (i : Fin 6) :
    s.mem.canWrite (frame s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [frame_pos]
  simpa only [Fin.val_mk, Nat.mul_add] using e.stackWrite ⟨10 + i.val, by have := i.isLt; omega⟩

theorem frame_aligned {base s extent g} (e : Entry base s extent g) :
    (frame s).toNat % 16 = 0 := by
  rw [frame_nat _ (by have := e.stackExtent; omega)]
  have := e.alignedStack
  omega

theorem loaded_before {base s extent g} (e : Entry base s extent g) : HasImage base (before s) := by
  intro i
  obtain ⟨al, x, b⟩ := e.loaded i
  have same := (before_agree s (fun a here there => e.imageStack a here (frame_member s there))).subspan
    (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨al, same.canExec.trans x, same.read32.trans b⟩

omit peerPlacement in
theorem ready_regs (base : Val) (s : State) :
    Peer.ARM64.node (ready base s) = node s ∧ Peer.ARM64.input (ready base s) = input s ∧
    Peer.ARM64.output (ready base s) = resultSlot s ∧
    (ready base s).readReg64 .lr = site base 5 := by
  simp [ready, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

theorem compose_peer {base s extent g} (e : Entry base s extent g) :
    Peer.ARM64.Entry (leaf base) (ready base s) extent g := by
  obtain ⟨nodeEq, inputEq, resultEq, linkEq⟩ := ready_regs base s
  have stackEq : Peer.ARM64.frame (ready base s) = stack s := by
    change frame s + 18446744073709551536#64 = stack s
    have h := stack_child s
    bv_omega
  have stateAgree : Agree (before s) s.mem (node s) extent :=
    before_agree s (fun a h w => e.stateStack a h (frame_member s w))
  have peerAgree : Agree (before s) s.mem (leaf base) 96 :=
    before_agree s (fun a h w => e.peerStack a h (frame_member s w))
  have slotAgree : Agree (before s) s.mem (Peer.ARM64.leaf (leaf base)) 76 :=
    before_agree s (fun a h w => e.slotStack a h (frame_member s w))
  have outputSpan {a : Val} (h : Span (resultSlot s) 8 a) :
      Span (stack s) 128 a := stack_member s (offset := 32) (by decide) h
  have inputSpan {a : Val} (h : Span (input s) 8 a) : Span (input s) 16 a := by
    rcases h with ⟨i, hi, ha⟩
    exact ⟨i, by omega, ha⟩
  have outFrame : Disjoint (resultSlot s) 8 (stack s) 80 := by
    intro a ho hl
    exact partition (base := stack s) (left := 80) (right := 48) (by decide) a hl
      (stack_frame s ▸ subspan (offset := 32) (show 32 + 8 ≤ 48 by decide) ho)
  refine {
    valid := e.valid
    wrapper := ?_
    callee := ?_
    running := e.running
    entryPC := rfl
    alignedStack := frame_aligned e
    frameExtent := ?_
    alignedState := nodeEq ▸ e.alignedState
    alignedInput := inputEq ▸ e.alignedInput
    alignedOutput := ?_
    stateExtent := ?_
    inputExtent := ?_
    outputExtent := ?_
    stackRead := ?_
    stackWrite := ?_
    stateRead := ?_
    stateRead32 := ?_
    inputRead := ?_
    outputWrite := ?_
    startWord := ?_
    countWord := ?_
    stateFrame := ?_
    inputFrame := ?_
    outputFrame := ?_
    inputState := ?_
    outputState := ?_
    outputInput := ?_
    wrapperFrame := ?_
    calleeFrame := ?_
    codeSeparate := e.peerSlot
    outputWrapper := ?_
    outputCallee := ?_
    resumeOutside := e.peerResume
    returnOutside := ?_
  }
  · intro i
    obtain ⟨al, ex, w⟩ := e.peer i
    have same := peerAgree.subspan (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
    exact ⟨al, same.canExec.trans ex, same.read32.trans w⟩
  · intro i
    obtain ⟨al, ex, w⟩ := e.slot i
    have bound : i.val < 19 := i.isLt
    have same := slotAgree.subspan (offset := 4 * i.val) (size := 4) (by omega)
    exact ⟨al, same.canExec.trans ex, same.read32.trans w⟩
  · change 80 ≤ (frame s).toNat
    rw [frame_nat _ (by have := e.stackExtent; omega)]
    have := e.stackExtent
    omega
  · rw [resultEq, resultSlot, BitVec.toNat_add]
    change ((frame s).toNat + 32) % 2^64 % 8 = 0
    have := frame_aligned e
    omega
  · rw [nodeEq]
    exact e.stateExtent
  · rw [inputEq]
    have := e.inputExtent
    omega
  · rw [resultEq, resultSlot, BitVec.toNat_add]
    change ((frame s).toNat + 32) % 2^64 + 8 ≤ 2^64
    have := (frame s).isLt
    have := frame_nat s (by have := e.stackExtent; omega)
    have := s.sp.isLt
    omega
  · intro i
    change (before s).canRead _ 8 = true
    rw [stackEq]
    apply before_read
    exact e.stackRead ⟨i.val, by have := i.isLt; omega⟩
  · intro i
    change (before s).canWrite _ 8 = true
    rw [stackEq, before_write]
    exact e.stackWrite ⟨i.val, by have := i.isLt; omega⟩
  · intro i hi
    change (before s).canRead _ 8 = true
    rw [nodeEq]
    apply before_read
    exact e.stateRead i hi
  · intro i hi
    change (before s).canRead _ 4 = true
    rw [nodeEq]
    apply before_read
    exact e.stateRead32 i hi
  · change (before s).canRead _ 8 = true
    rw [inputEq]
    exact before_read _ _ _ e.inputRead
  · change (before s).canWrite _ 8 = true
    rw [resultEq, before_write]
    exact stack_write e 4
  · change (before s).read64 _ = _
    rw [nodeEq]
    exact (stateAgree.subspan (offset := 1328) (size := 8) (by
      have := e.valid.startAfterHeader
      have := e.valid.inState
      omega)).read64.trans e.startWord
  · change (before s).read64 _ = _
    rw [nodeEq]
    exact (stateAgree.subspan (offset := 1336) (size := 8) (by
      have := e.valid.startAfterHeader
      have := e.valid.inState
      omega)).read64.trans e.countWord
  · rw [nodeEq, stackEq]
    exact fun a h w => e.stateStack a h (lower_member s w)
  · rw [inputEq, stackEq]
    exact fun a h w => e.inputStack a (inputSpan h) (lower_member s w)
  · simpa only [resultEq, stackEq] using outFrame
  · rw [inputEq, nodeEq]
    exact fun a h w => e.inputState a (inputSpan h) w
  · rw [resultEq, nodeEq]
    exact fun a h w => e.stateStack a w (outputSpan h)
  · rw [resultEq, inputEq]
    exact fun a h w => e.inputStack a (inputSpan w) (outputSpan h)
  · rw [stackEq]
    exact fun a h w => e.peerStack a h (lower_member s w)
  · rw [stackEq]
    exact fun a h w => e.slotStack a h (lower_member s w)
  · rw [resultEq]
    exact fun a h w => e.peerStack a w (outputSpan h)
  · rw [resultEq]
    exact fun a h w => e.slotStack a w (outputSpan h)
  · rw [linkEq]
    have inside : Span base 56 (site base 5) := ⟨20, by decide, rfl⟩
    exact ⟨e.imagePeer _ inside, e.imageSlot _ inside⟩

omit placement peerPlacement in
theorem nextSite (base : Val) (i : Nat) : site base i + 4#64 = site base (i+1) := by
  simp only [site, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem retireAt {base : Val} {s t : State} {event : Access} (i : Fin 14)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i) (permit : Peer.ARM64.granted s instructions[i.val]!)
    (step : (program base).evalInst instructions[i.val]! s = t)
    (obs : Peer.ARM64.observed s instructions[i.val]! = event) : Step base s t event := by
  subst t event
  exact .wrapper i running pc (pc ▸ fetch loaded i) permit

end Libp2p.OnAppScore.ARM64
