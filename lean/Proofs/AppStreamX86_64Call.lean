import Proofs.AppStreamX86_64Setup
import Proofs.StreamX86_64Equal

namespace Libp2p.AppStream.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

variable [Placement] [Stream.X86_64.Placement]

set_option maxRecDepth 1000000
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false

theorem nested_stack (s : Cpu) (base : Val) :
    Stream.X86_64.privateStack (staged base s 5) = wholeFrame s := by
  change pushed s - 64#64 = _
  rw [pushed_offset, BitVec.sub_sub]
  rfl

theorem pushNat (s : Cpu) (enough : 128 ≤ s.regs.rsp.toNat) :
    (pushed s).toNat = s.regs.rsp.toNat - 64 := by
  rw [pushed_offset]
  exact BitVec.toNat_sub_of_le (show 64#64 ≤ s.regs.rsp from (show 64 ≤ s.regs.rsp.toNat by omega))

theorem resultAddress (s : Cpu) : resultSlot s = wholeFrame s + 120#64 := by
  unfold resultSlot
  rw [frame_offset, BitVec.add_assoc]
  rfl

theorem readAgree {m n : Mem} {p : Val} (stable : Agree m n p 8) :
    m.readSize .q p = n.readSize .q p :=
  Mem.readN_congr _ _ _ 8 (fun i hi => stable _ ⟨i, hi, rfl⟩)

theorem savedResume (base : Val) (s : Cpu) :
    (staged base s 5).mem.readSize .q (pushed s) = site base 5 :=
  readSize_writeSize_q _ _ _

theorem resultApart (s : Cpu) :
    Disjoint (resultSlot s) 8 (wholeFrame s) 72 := by
  intro a out frame
  obtain ⟨i, hi, ei⟩ := out
  obtain ⟨j, hj, ej⟩ := frame
  have same : BitVec.ofNat 64 (120 + i) = BitVec.ofNat 64 j := by
    apply (BitVec.add_right_inj (wholeFrame s)).mp
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact (by simpa only [resultAddress] using ei.symm.trans ej)
  have nat := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 120 + i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega)] at nat
  omega

theorem nested_entry {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : Stream.X86_64.Entry (leaf base) (invoke s) extent g := by
  rw [invoke_staged e]
  let t := staged base s 5
  have st : t.regs.rsp = pushed s := rfl
  have o : t.regs.rdx = resultSlot s := rfl
  have node : t.regs.rdi = s.regs.rdi := rfl
  have input : t.regs.rsi = s.regs.rsi := rfl
  have nested : Stream.X86_64.privateStack t = wholeFrame s := nested_stack s base
  have stackFit := e.frameExtent.1
  have inSize := pushNat s stackFit
  have resultNat : (resultSlot s).toNat = s.regs.rsp.toNat - 8 := by
    have fit : (56 : BitVec 64) ≤ s.regs.rsp :=
      (show 56 ≤ s.regs.rsp.toNat by have := e.frameExtent.1; omega)
    simp only [resultSlot, frame, BitVec.toNat_add, BitVec.toNat_sub_of_le fit]
    change (s.regs.rsp.toNat - 56 + 48) % 2^64 = _
    have limit := s.regs.rsp.isLt
    omega
  have fState := stagedMemoryAgree (base := base) e.stateFrame
  have fSlot := stagedMemoryAgree (base := base) e.slotFrame
  have fStream := stagedMemoryAgree (base := base) e.streamFrame
  have returnAddr : t.mem.readSize .q t.regs.rsp = site base 5 := savedResume base s
  have frame72 (a : Val) (inside : Span (wholeFrame s) 72 a) :
      Span (wholeFrame s) 136 a := by
    obtain ⟨i, hi, same⟩ := inside
    exact ⟨i, by omega, same⟩
  have resultWord (a : Val) (inside : Span (resultSlot s) 8 a) :
      Span (wholeFrame s) 136 a := by
    rw [resultAddress] at inside
    exact subspan (offset := 120) (size := 8) (by decide) inside
  have callerInWrapper : Span base image.length (site base 5) :=
    ⟨24, by change 24 < 75; decide, rfl⟩
  refine
    { valid := e.valid
      wrapper := Stream.X86_64.image_agree fStream e.streamImage
      callee := ?_
      running := e.running
      entryPC := rfl
      alignedStack := ?_
      stateAligned := e.stateAligned
      inputAligned := e.inputAligned
      outputAligned := ?_
      stateExtent := e.stateExtent
      inputExtent := e.inputExtent
      outputExtent := ?_
      frameExtent := ?_
      stateReadable := e.stateReadable
      inputReadable := e.inputReadable
      outputWritable := ?_
      frameAccessible := ?_
      calleePC := e.slotPC
      resumePC := e.streamResumePC
      returnPC := ?_
      startWord := ?_
      countWord := ?_
      leafSkipCanonical := e.slotSkipPC
      stateFrame := ?_
      inputFrame := ?_
      outputFrame := ?_
      inputState := e.inputState
      outputState := ?_
      outputInput := ?_
      wrapperFrame := ?_
      calleeFrame := ?_
      outputWrapper := ?_
      outputCallee := ?_
      codeSeparate := e.streamSlotApart
      returnOutside := ?_ }
  · unfold Slot.X86_64.ImageLoaded Slot.X86_64.memoryImage at *
    refine Eq.trans ?_ e.slotImage
    apply List.map_congr_left
    intro i hi
    change UInt8.ofBitVec (t.mem.read (slotCode base + BitVec.ofNat 64 i)) = _
    rw [fSlot _ ⟨i, List.mem_range.mp hi, rfl⟩]
  · rw [st, inSize]
    have := e.alignedStack
    omega
  · rw [o, resultNat]
    have := e.alignedStack
    omega
  · rw [o, resultNat]
    have := s.regs.rsp.isLt
    omega
  · rw [st, inSize]
    have := s.regs.rsp.isLt
    omega
  · intro i
    rw [o, resultAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.frameAccessible ⟨120 + i.val, by have := i.isLt; omega⟩
  · intro i
    rw [nested]
    exact e.frameAccessible ⟨i.val, by have := i.isLt; omega⟩
  · rw [returnAddr]
    exact e.codeCanonical ⟨24, by decide⟩
  · have enough : 1312 + 8 ≤ extent := by have := e.valid.startAfterHeader; have := e.valid.inState; omega
    exact (readAgree (fun a h => fState a (subspan (offset := 1312) enough h))).trans e.startWord
  · have enough : 1320 + 8 ≤ extent := by have := e.valid.startAfterHeader; have := e.valid.inState; omega
    exact (readAgree (fun a h => fState a (subspan (offset := 1320) enough h))).trans e.countWord
  · rw [node, nested]
    exact fun a state frame => e.stateFrame a state (frame72 a frame)
  · rw [input, nested]
    exact fun a input frame => e.inputFrame a input (frame72 a frame)
  · rw [o, nested]
    exact resultApart s
  · rw [o, node]
    exact fun a out state => e.stateFrame a state (resultWord a out)
  · rw [o, input]
    exact fun a out input => e.inputFrame a input (resultWord a out)
  · rw [nested]
    exact fun a code frame => e.streamFrame a code (frame72 a frame)
  · rw [nested]
    exact fun a code frame => e.slotFrame a code (frame72 a frame)
  · rw [o]
    exact fun a out code => e.streamFrame a code (resultWord a out)
  · rw [o]
    exact fun a out code => e.slotFrame a code (resultWord a out)
  · rw [returnAddr]
    exact ⟨e.appStreamApart _ callerInWrapper, e.appSlotApart _ callerInWrapper⟩

theorem invocationValue {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Stream.X86_64.result (invoke s) g = BitVec.ofNat 64 (live s g) := by
  rw [invoke_staged e]
  have input : (staged base s 5).mem.readSize .q (staged base s 5).regs.rsi = handle s :=
    readAgree (stagedMemoryAgree (base := base) e.inputFrame)
  unfold Stream.X86_64.result live
  rw [input]
  apply congrArg (BitVec.ofNat 64)
  apply lookupLive_congr
  intro present
  let offset := g.start + (handle s).toNat % 2^32 * Stream.stride
  have fits : offset + 8 ≤ extent := by
    have := e.valid.inState
    unfold offset Stream.stride at *
    omega
  apply readAgree
  intro a ha
  exact stagedMemoryAgree (base := base) e.stateFrame a (subspan (offset := offset) fits ha)

theorem liftStream {base : Val} {before after : Cpu} {trace : List Access}
    (run : Stream.X86_64.Retires (leaf base) trace before after) :
    Retires base trace before after := by
  induction run with
  | done => exact .done _
  | next step _ ih => exact .next (.stream step) ih

structure NestedResult (base : Val) (s : Cpu) (g : Geometry) (mid : Cpu) : Prop where
  run : Retires base (Stream.X86_64.trace (leaf base) (invoke s) g) (invoke s) mid
  entry : mid.rip = site base 5
  stack : mid.regs.rsp = frame s
  running : mid.ms = none
  registers : ∀ r, Stream.X86_64.Preserved r → mid.regs.get r = (invoke s).regs.get r
  mem : mid.mem = Stream.X86_64.returnMemory (leaf base) (invoke s) g
  readOffset : mid.mem.readSize .q (resultSlot s) = BitVec.ofNat 64 (live s g)
  oracle : mid.oracle.bits = (invoke s).oracle.bits
  ambient : VarintLength.X86_64.ambient mid = VarintLength.X86_64.ambient (invoke s)

theorem actualStream {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : ∃ mid, NestedResult base s g mid := by
  have nested := nested_entry e
  have proof := Stream.X86_64.equal
  obtain ⟨mid, run, pc, _, unique⟩ := proof.termination _ _ _ _ nested
  obtain ⟨ref, re, _, mem, offset⟩ := proof.reference _ _ _ _ nested
  obtain ⟨abi, ab, _, stack, running, regs⟩ := proof.abi _ _ _ _ nested
  obtain ⟨eff, ef, oracle, ambient⟩ := proof.effects _ _ _ _ nested
  cases unique ref re
  cases unique abi ab
  cases unique eff ef
  have ret : (invoke s).mem.readSize .q (invoke s).regs.rsp = site base 5 := by
    rw [invoke_staged e]
    exact savedResume base s
  have sp : (invoke s).regs.rsp + 8#64 = frame s := by
    rw [invoke_staged e]
    change (frame s - 8) + 8#64 = _
    exact BitVec.sub_add_cancel _ _
  have forOffset : (invoke s).regs.rdx = resultSlot s := by
    rw [invoke_staged e]
    rfl
  rw [forOffset] at offset
  exact ⟨mid, liftStream run, pc.trans ret, stack.trans sp, running, regs, mem,
    offset.trans (invocationValue e), oracle, ambient⟩

end Libp2p.AppStream.X86_64
