import Proofs.OnSentX86_64Setup
import Proofs.ConnX86_64Equal

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

theorem lookupStack (base : Val) (s : Cpu) :
    Conn.X86_64.privateStack (calleeEntryState base s) = extentStack s := by
  change s.regs.rsp - 64#64 - 64#64 = s.regs.rsp - 128#64
  rw [BitVec.sub_sub]
  rfl

theorem inStack (s : Cpu) {p : Val} (h : Span (stack s) 8 p) :
    Span (extentStack s) 136 p := by
  rw [← stack_frame s] at h
  exact subspan (offset := 64) (by decide) h

theorem wordInStack (s : Cpu) {p : Val} {i : Nat} (fits : 72+i+8 ≤ 136)
    (h : Span (stackWord s i) 8 p) : Span (extentStack s) 136 p := by
  rw [word_address] at h
  exact subspan (offset := 72+i) fits h

theorem spills_agree (base : Val) (s : Cpu) {p : Val} {n : Nat}
    (sep : Disjoint p n (extentStack s) 136) : Agree (spills base s) s.mem p n := by
  unfold spills
  apply Agree.writeWord
  · apply Agree.writeWord
    · apply Agree.writeWord
      · exact fun _ _ => rfl
      · exact fun a dat h => sep a dat (wordInStack s (by decide) h)
    · exact fun a dat h => sep a dat (wordInStack s (by decide) h)
  · exact fun a dat h => sep a dat (inStack s h)

theorem inputRange (s : Cpu) {p : Val} (h : Span (s.regs.rsi + 16#64) 8 p) :
    Span s.regs.rsi eventBytes p := subspan (offset := 16) (by decide) h

theorem narrowStack (s : Cpu) {p : Val} (h : Span (extentStack s) 72 p) :
    Span (extentStack s) 136 p := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, by omega, rfl⟩

set_option maxHeartbeats 2500000 in
theorem outputAway (s : Cpu) : Disjoint (stackWord s 48) 8 (extentStack s) 72 := by
  rw [word_address]
  rintro p ⟨i, hi, first⟩ ⟨j, hj, second⟩
  have common : extentStack s + BitVec.ofNat 64 (72+48+i) =
      extentStack s + BitVec.ofNat 64 j := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using first.symm.trans second
  have addr := (BitVec.add_right_inj (extentStack s)).mp common
  have vals := congrArg BitVec.toNat addr
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 72+48+i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega)] at vals
  omega

theorem savedResume (base : Val) (s : Cpu) :
    (spills base s).readSize .q (stack s) = site base 6 := by
  unfold spills
  exact readSize_writeSize_q _ _ _

theorem checked_entry {base : Val} {s : Cpu} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) : Conn.X86_64.Entry (conn base) (calleeEntryState base s) extent g := by
  have hstack : (stack s).toNat = s.regs.rsp.toNat - 64 := by
    change (s.regs.rsp - 64#64).toNat = _
    apply BitVec.toNat_sub_of_le
    change 64 ≤ s.regs.rsp.toNat
    have := e.frameExtent.1
    omega
  have hframe : (frame s).toNat = s.regs.rsp.toNat - 56 := by
    change (s.regs.rsp - 56#64).toNat = _
    apply BitVec.toNat_sub_of_le
    change 56 ≤ s.regs.rsp.toNat
    have := e.frameExtent.1
    omega
  have hinput : (s.regs.rsi + 16#64).toNat = s.regs.rsi.toNat + 16 := by
    have h := e.inputExtent
    unfold eventBytes at h
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change s.regs.rsi.toNat + 16 < 2^64; omega)
  have hout : (stackWord s 48).toNat = s.regs.rsp.toNat - 8 := by
    have cap := s.regs.rsp.isLt
    have room := e.frameExtent.1
    change (frame s + 48#64).toNat = _
    rw [BitVec.toNat_add, hframe]
    change (s.regs.rsp.toNat - 56 + 48) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have stateAgree := spills_agree base s e.stateFrame
  have code := spills_agree base s e.lookupFrame
  have slot := spills_agree base s e.slotFrame
  have resume : Span base image.length (site base 6) := ⟨28, by decide, rfl⟩
  refine {
    valid := e.valid
    wrapper := ?_
    callee := ?_
    running := ConnHandle.X86_64.subtract s e.running |>.2.2.2
    entryPC := rfl
    alignedStack := ?_
    stateAligned := e.alignedState
    inputAligned := ?_
    outputAligned := ?_
    stateExtent := e.stateExtent
    inputExtent := ?_
    outputExtent := ?_
    frameExtent := ?_
    stateReadable := e.stateCanonical
    inputReadable := ?_
    outputWritable := ?_
    frameAccessible := ?_
    calleePC := e.slotPC
    resumePC := e.connResume
    returnPC := ?_
    startWord := ?_
    countWord := ?_
    leafSkipCanonical := e.slotSkip
    stateFrame := ?_
    inputFrame := ?_
    outputFrame := ?_
    inputState := ?_
    outputState := ?_
    outputInput := ?_
    wrapperFrame := ?_
    calleeFrame := ?_
    outputWrapper := ?_
    outputCallee := ?_
    codeSeparate := e.codeSeparate
    returnOutside := ?_ }
  · unfold Conn.X86_64.HasImage Conn.X86_64.memoryImage
    rw [← e.lookupCode]
    apply List.map_congr_left
    intro i member
    exact congrArg UInt8.ofBitVec (code _ ⟨i, List.mem_range.mp member, rfl⟩)
  · unfold Slot.X86_64.ImageLoaded Slot.X86_64.memoryImage
    rw [← e.slotCode]
    apply List.map_congr_left
    intro i member
    exact congrArg UInt8.ofBitVec (slot _ ⟨i, List.mem_range.mp member, rfl⟩)
  · change (stack s).toNat % 16 = 8
    rw [hstack]
    have := e.alignedStack
    have := e.frameExtent.1
    omega
  · change (s.regs.rsi + 16#64).toNat % 8 = 0
    rw [hinput]
    have := e.alignedInput
    omega
  · change (stackWord s 48).toNat % 8 = 0
    rw [hout]
    have := e.alignedStack
    have := e.frameExtent.1
    omega
  · change (s.regs.rsi + 16#64).toNat + 8 ≤ 2^64
    rw [hinput]
    have := e.inputExtent
    unfold eventBytes at this
    omega
  · change (stackWord s 48).toNat + 8 ≤ 2^64
    rw [hout]
    have := s.regs.rsp.isLt
    have := e.frameExtent.1
    omega
  · change 64 ≤ (stack s).toNat ∧ (stack s).toNat + 8 ≤ 2^64
    rw [hstack]
    have := e.frameExtent
    omega
  · intro i
    change canonical (s.regs.rsi + 16#64 + BitVec.ofNat 64 i.val) = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.inputCanonical ⟨16+i.val, by have := i.isLt; unfold eventBytes; omega⟩
  · intro i
    change canonical (stackWord s 48 + BitVec.ofNat 64 i.val) = true
    rw [word_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.frameCanonical ⟨120+i.val, by have := i.isLt; omega⟩
  · intro i
    rw [lookupStack]
    exact e.frameCanonical ⟨i.val, by have := i.isLt; omega⟩
  · change canonical ((spills base s).readSize .q (stack s)) = true
    rw [savedResume]
    exact e.onSentResume
  · change (spills base s).readSize .q (stateWord s 1296) = _
    have fits : 1296 + 8 ≤ extent := by
      have := e.valid.startAfterHeader
      have := e.valid.inState
      omega
    have agreement : Agree (spills base s) s.mem (stateWord s 1296) 8 :=
      fun p h => stateAgree p (subspan (offset := 1296) fits h)
    exact agreement.readWord.trans e.startWord
  · change (spills base s).readSize .q (stateWord s 1304) = _
    have fits : 1304 + 8 ≤ extent := by
      have := e.valid.startAfterHeader
      have := e.valid.inState
      omega
    have agreement : Agree (spills base s) s.mem (stateWord s 1304) 8 :=
      fun p h => stateAgree p (subspan (offset := 1304) fits h)
    exact agreement.readWord.trans e.countWord
  · rw [lookupStack]
    exact fun p h st => e.stateFrame p h (narrowStack s st)
  · rw [lookupStack]
    exact fun p h st => e.inputFrame p (inputRange s h) (narrowStack s st)
  · rw [lookupStack]
    exact outputAway s
  · exact fun p h st => e.inputState p (inputRange s h) st
  · exact fun p h st => e.stateFrame p st (wordInStack s (by decide) h)
  · exact fun p h inp => e.inputFrame p (inputRange s inp) (wordInStack s (by decide) h)
  · rw [lookupStack]
    exact fun p h st => e.lookupFrame p h (narrowStack s st)
  · rw [lookupStack]
    exact fun p h st => e.slotFrame p h (narrowStack s st)
  · exact fun p h code => e.lookupFrame p code (wordInStack s (by decide) h)
  · exact fun p h code => e.slotFrame p code (wordInStack s (by decide) h)
  · change ¬ Span (conn base) _ ((spills base s).readSize .q (stack s)) ∧
      ¬ Span (Conn.X86_64.leaf (conn base)) _ ((spills base s).readSize .q (stack s))
    rw [savedResume]
    exact ⟨e.wrapperLookup _ resume, e.wrapperSlot _ resume⟩

end Libp2p.OnSent.X86_64

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

theorem stack_initial (s : Cpu) : s.regs.rsp = extentStack s + 128#64 := by
  rw [extentStack, BitVec.sub_add_cancel]

theorem stack_disjoint (s : Cpu) {i j : Nat} (fitsI : i+8 ≤ 136) (fitsJ : j+8 ≤ 136)
    (separate : i+8 ≤ j ∨ j+8 ≤ i) :
    Disjoint (extentStack s + BitVec.ofNat 64 i) 8 (extentStack s + BitVec.ofNat 64 j) 8 := by
  rintro p ⟨a, ha, lhs⟩ ⟨b, hb, rhs⟩
  have common : extentStack s + BitVec.ofNat 64 (i+a) = extentStack s + BitVec.ofNat 64 (j+b) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using lhs.symm.trans rhs
  have address := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp common)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i+a < 2^64 by omega),
    Nat.mod_eq_of_lt (show j+b < 2^64 by omega)] at address
  omega

theorem storedRoot (base : Val) (s : Cpu) :
    (spills base s).readSize .q (stackWord s 32) = s.regs.rdi := by
  unfold spills
  apply Eq.trans (Agree.writeWord (m := (s.mem.writeSize .q (stackWord s 32) s.regs.rdi).writeSize .q
    (stackWord s 40) s.regs.rsi) (fun _ _ => rfl) (show Disjoint (stackWord s 32) 8 (stack s) 8 from by
      rw [word_address, ← stack_frame]
      exact stack_disjoint s (by decide) (by decide) (.inr (by decide)))).readWord
  apply Eq.trans (Agree.writeWord (m := s.mem.writeSize .q (stackWord s 32) s.regs.rdi)
    (fun _ _ => rfl) (show Disjoint (stackWord s 32) 8 (stackWord s 40) 8 from by
      rw [word_address, word_address]
      exact stack_disjoint s (by decide) (by decide) (.inl (by decide)))).readWord
  exact readSize_writeSize_q _ _ _

theorem storedInput (base : Val) (s : Cpu) :
    (spills base s).readSize .q (stackWord s 40) = s.regs.rsi := by
  unfold spills
  apply Eq.trans (Agree.writeWord (m := (s.mem.writeSize .q (stackWord s 32) s.regs.rdi).writeSize .q
    (stackWord s 40) s.regs.rsi) (fun _ _ => rfl) (show Disjoint (stackWord s 40) 8 (stack s) 8 from by
      rw [word_address, ← stack_frame]
      exact stack_disjoint s (by decide) (by decide) (.inr (by decide)))).readWord
  exact readSize_writeSize_q _ _ _

theorem storedCaller (base : Val) (s : Cpu) :
    (spills base s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  unfold spills
  have ap (i : Nat) (fits : 72+i+8 ≤ 128) : Disjoint s.regs.rsp 8 (stackWord s i) 8 := by
    rw [word_address, stack_initial s]
    exact stack_disjoint s (by decide) (by omega) (.inr fits)
  have call : Disjoint s.regs.rsp 8 (stack s) 8 := by
    rw [← stack_frame, stack_initial s]
    exact stack_disjoint s (by decide) (by decide) (.inr (by decide))
  apply Agree.readWord
  apply Agree.writeWord _ call
  apply Agree.writeWord _ (ap 40 (by decide))
  apply Agree.writeWord _ (ap 32 (by decide))
  exact fun _ _ => rfl

theorem savedNotLookup (base : Val) (s : Cpu) {i : Nat} (low : 72 ≤ i) (high : i+8 ≤ 136) :
    Disjoint (extentStack s + BitVec.ofNat 64 i) 8
      (Conn.X86_64.privateStack (calleeEntryState base s)) 72 := by
  rw [lookupStack]
  rintro p ⟨a, ha, lhs⟩ ⟨b, hb, rhs⟩
  have common : extentStack s + BitVec.ofNat 64 (i+a) = extentStack s + BitVec.ofNat 64 b := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using lhs.symm.trans rhs
  have address := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp common)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i+a < 2^64 by omega),
    Nat.mod_eq_of_lt (show b < 2^64 by omega)] at address
  omega

theorem result_matches {base : Val} {s : Cpu} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    Conn.X86_64.result (calleeEntryState base s) g =
      BitVec.ofNat 64 (Conn.lookup g (wordsAt s) (request s g).event.connection) := by
  have same : Agree (spills base s) s.mem (s.regs.rsi + 16#64) 8 :=
    fun a h => spills_agree base s e.inputFrame a (inputRange s h)
  have stateSame := spills_agree base s e.stateFrame
  change BitVec.ofNat 64 (Conn.lookup g
    (fun n => (spills base s).readSize .q (stateWord s n))
    ((spills base s).readSize .q (s.regs.rsi + 16#64))) = _
  rw [same.readWord]
  change BitVec.ofNat 64 (Conn.lookup g _ (request s g).event.connection) = _
  unfold Conn.lookup
  dsimp only
  split <;> rename_i valid
  · have fits := e.valid.inState
    have range : g.start + (request s g).event.connection.toNat % 2^32 * Conn.stride + 8 ≤ extent := by
      unfold Conn.stride at *
      omega
    have header : Agree (spills base s) s.mem
        (stateWord s (g.start + (request s g).event.connection.toNat % 2^32 * Conn.stride)) 8 :=
      fun a h => stateSame a (subspan range h)
    generalize (request s g).event.connection = handle at *
    let off := g.start + handle.toNat % 2^32 * Conn.stride
    show BitVec.ofNat 64 (if ((spills base s).readSize .q (stateWord s off)).toNat % 2^32 =
      handle.toNat / 2^32 ∧ ((spills base s).readSize .q (stateWord s off)).toNat / 2^32 ≠ 0
      then off else 0) = BitVec.ofNat 64 (if (wordsAt s off).toNat % 2^32 =
      handle.toNat / 2^32 ∧ (wordsAt s off).toNat / 2^32 ≠ 0 then off else 0)
    exact congrArg (fun (r : Val) => BitVec.ofNat 64 (if r.toNat % 2^32 = handle.toNat / 2^32 ∧
      r.toNat / 2^32 ≠ 0 then off else 0)) header.readWord
  · rfl

end Libp2p.OnSent.X86_64
