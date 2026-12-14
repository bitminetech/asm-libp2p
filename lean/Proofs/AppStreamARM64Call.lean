import Proofs.AppStreamARM64Frame
import Proofs.StreamARM64Equal

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open Slot.ARM64 (x2)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

theorem append {base : Val} {a b c : State} {initial rest : List Access}
    (p : Retires base initial a b) (q : Retires base rest b c) :
    Retires base (initial ++ rest) a c := by
  induction p with
  | done => exact q
  | next h _ ih => exact .next h (ih q)

theorem liftStream {base : Val} {s t : State} {trace : List Access}
    (run : Stream.ARM64.Retires (leaf base) trace s t) : Retires base trace s t := by
  induction run with
  | done => exact .done _
  | next step _ ih => exact .next (.stream step) ih

theorem invokeNode (base : Val) (s : State) : node (invoke base s) = node s := rfl
theorem invokeInput (base : Val) (s : State) : input (invoke base s) = input s := rfl
theorem invokeOutput (base : Val) (s : State) : Stream.ARM64.output (invoke base s) = callOutput s := rfl
theorem invokeReturn (base : Val) (s : State) : (invoke base s).readReg64 .lr = site base 5 := rfl
theorem invokeFrame (base : Val) (s : State) : Stream.ARM64.frame (invoke base s) = wholeFrame s := by
  unfold invoke Stream.ARM64.frame wholeFrame
  change (s.sp + 18446744073709551568#64) + 18446744073709551568#64 = s.sp - 96#64
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem callOutputOffset (s : State) : callOutput s = wholeFrame s + 80#64 := by
  rw [callOutput, frame_delta, BitVec.add_assoc]
  rfl

theorem outputInFrame (s : State) {a : Val} (h : Span (callOutput s) 8 a) :
    Span (wholeFrame s) 96 a := by
  rw [callOutputOffset] at h
  exact subspan (offset := 80) (size := 8) (by decide) h

theorem nestedFrame {base : Val} {s : State} {a : Val}
    (h : Span (Stream.ARM64.frame (invoke base s)) 48 a) : Span (wholeFrame s) 96 a := by
  rw [invokeFrame] at h
  exact subspan (offset := 0) (size := 48) (by decide)
    (by simpa using h)

theorem nestedOutputApart (s : State) {a : Val}
    (hOut : Span (callOutput s) 8 a) (hLower : Span (wholeFrame s) 48 a) : False := by
  rw [callOutputOffset] at hOut
  obtain ⟨i, hi, hia⟩ := hOut
  obtain ⟨j, hj, hja⟩ := hLower
  have eq : 80#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
    apply (BitVec.add_right_inj (wholeFrame s)).mp
    rw [← BitVec.add_assoc]
    exact hia.symm.trans hja
  have natEq := congrArg BitVec.toNat eq
  have il : i < 2^64 := by omega
  have jl : j < 2^64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt il, Nat.mod_eq_of_lt jl] at natEq
  rw [Nat.mod_eq_of_lt (show 80 < 2^64 by decide), Nat.mod_eq_of_lt (show 80 + i < 2^64 by omega)] at natEq
  omega

theorem appResume (base : Val) : Span base 76 (site base 5) :=
  ⟨20, by decide, rfl⟩

theorem nestedEntry {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : Stream.ARM64.Entry (leaf base) (invoke base s) extent g := by
  have frameFits := e.frameExtent
  have frameValue := frameNat s (by omega)
  have frameAligned : (frame s).toNat % 16 = 0 := by
    rw [frameValue]
    have a := e.alignedStack
    omega
  have resultExtent : (callOutput s).toNat = s.sp.toNat - 16 := by
    unfold callOutput
    rw [BitVec.toNat_add, frameValue]
    have limit := s.sp.isLt
    change (s.sp.toNat - 48 + 32) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine {
    valid := e.valid
    wrapper := ?_, callee := ?_
    running := e.running, entryPC := rfl
    alignedStack := frameAligned, frameExtent := by change 48 ≤ (frame s).toNat; omega
    alignedState := e.alignedState, alignedInput := e.alignedInput, alignedOutput := ?_
    stateExtent := e.stateExtent, inputExtent := e.inputExtent, outputExtent := ?_
    stackRead := ?_, stackWrite := ?_, stateRead := ?_, inputRead := ?_, outputWrite := ?_
    startWord := ?_, countWord := ?_, stateFrame := ?_, inputFrame := ?_, outputFrame := ?_
    inputState := e.inputState, outputState := ?_, outputInput := ?_
    wrapperFrame := ?_, calleeFrame := ?_, codeSeparate := e.streamSlotApart
    outputWrapper := ?_, outputCallee := ?_, resumeOutside := ?_, returnOutside := ?_ }
  · intro i
    obtain ⟨align, run, word⟩ := e.streamImage i
    have h := (prefixAgree s (appFrameApart e.streamFrame)).subspan
      (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
    exact ⟨align, h.canExec.trans run, h.read32.trans word⟩
  · intro i
    obtain ⟨align, run, word⟩ := e.slotImage i
    have h := (prefixAgree s (appFrameApart e.slotFrame)).subspan
      (offset := 4 * i.val) (size := 4) (by have h : i.val < 19 := i.isLt; omega)
    exact ⟨align, h.canExec.trans run, h.read32.trans word⟩
  · rw [invokeOutput, resultExtent]
    have a := e.alignedStack
    omega
  · rw [invokeOutput, resultExtent]
    have upper := s.sp.isLt
    omega
  · intro i
    rw [invokeFrame]
    exact prefix_canRead s _ _ (e.stackRead ⟨i.val, by have := i.isLt; omega⟩)
  · intro i
    rw [invokeFrame]
    exact (prefix_canWrite s _ _).trans (e.stackWrite ⟨i.val, by have := i.isLt; omega⟩)
  · intro i inside
    exact prefix_canRead s _ _ (e.stateRead i inside)
  · exact prefix_canRead s _ _ e.inputRead
  · rw [invokeOutput, callOutputOffset]
    exact (prefix_canWrite s _ _).trans (e.stackWrite 10)
  · have h := (prefixAgree s (appFrameApart e.stateFrame)).subspan
      (offset := 1312) (size := 8) (by have := e.valid.startAfterHeader; have := e.valid.inState; omega)
    exact h.read64.trans e.startWord
  · have h := (prefixAgree s (appFrameApart e.stateFrame)).subspan
      (offset := 1320) (size := 8) (by have := e.valid.startAfterHeader; have := e.valid.inState; omega)
    exact h.read64.trans e.countWord
  · intro a stateLocal stackLocal
    exact e.stateFrame a stateLocal (nestedFrame stackLocal)
  · intro a arg stackLocal
    exact e.inputFrame a arg (nestedFrame stackLocal)
  · intro a out stackLocal
    rw [invokeFrame] at stackLocal
    exact nestedOutputApart s out stackLocal
  · intro a out state
    exact e.stateFrame a state (outputInFrame s out)
  · intro a out arg
    exact e.inputFrame a arg (outputInFrame s out)
  · intro a code stackLocal
    exact e.streamFrame a code (nestedFrame stackLocal)
  · intro a code stackLocal
    exact e.slotFrame a code (nestedFrame stackLocal)
  · intro a out code
    exact e.streamFrame a code (outputInFrame s out)
  · intro a out code
    exact e.slotFrame a code (outputInFrame s out)
  · intro inSlot
    exact e.streamSlotApart _ ⟨44, by decide, rfl⟩ inSlot
  · exact ⟨e.appStreamApart _ (appResume base), e.appSlotApart _ (appResume base)⟩

theorem invocationHandle {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : Stream.ARM64.handle (invoke base s) = handle s :=
  (prefixAgree s (appFrameApart e.inputFrame)).read64

theorem streamResult {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Stream.ARM64.result (invoke base s) g = BitVec.ofNat 64 (live s g) := by
  have handleEqual := invocationHandle e
  unfold Stream.ARM64.result live
  rw [handleEqual]
  apply congrArg (BitVec.ofNat 64)
  apply lookupLive_congr
  intro inRange
  have enough : g.start + (handle s).toNat % 2^32 * Stream.stride + 8 ≤ extent := by
    have fits := e.valid.inState
    unfold Stream.stride at fits ⊢
    omega
  have h := (prefixAgree s (appFrameApart e.stateFrame)).subspan
    (offset := g.start + (handle s).toNat % 2^32 * Stream.stride) (size := 8) enough
  exact h.read64

structure NestedResult (base : Val) (s : State) (g : Geometry) (mid : State) : Prop where
  run : Retires base (Stream.ARM64.fullTrace (leaf base) (invoke base s) g) (invoke base s) mid
  pc : mid.pc = site base 5
  sp : mid.sp = frame s
  status : mid.status = s.status
  registers : ∀ i : BitVec 5, 9 ≤ i.toNat → mid.readReg64 (.gpr i) = (invoke base s).readReg64 (.gpr i)
  memory : mid.mem = Stream.ARM64.finalMemory (invoke base s) g
  readOffset : mid.mem.read64 (callOutput s) = BitVec.ofNat 64 (live s g)
  trace : mid.trace = s.trace
  ambient : VarintLength.ARM64.ambient mid = VarintLength.ARM64.ambient {s with sp := frame s}

theorem actualStream {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : ∃ mid, NestedResult base s g mid := by
  have entry := nestedEntry e
  have equal := Stream.ARM64.equal
  obtain ⟨mid, run, pc, _, unique⟩ := equal.termination _ _ _ _ entry
  obtain ⟨ref, refRun, _, refMem, refWord⟩ := equal.reference _ _ _ _ entry
  obtain ⟨abi, abiRun, _, abiSp, abiStatus, abiRegs⟩ := equal.abi _ _ _ _ entry
  obtain ⟨eff, effRun, effTrace, effAmbient⟩ := equal.effects _ _ _ _ entry
  cases unique ref refRun
  cases unique abi abiRun
  cases unique eff effRun
  rw [invokeReturn] at pc
  rw [invokeOutput] at refWord
  have word := refWord.trans (streamResult e)
  refine ⟨mid, liftStream run, pc, abiSp, abiStatus, abiRegs, refMem, word, effTrace, ?_⟩
  have same : VarintLength.ARM64.ambient (invoke base s) =
      VarintLength.ARM64.ambient {s with sp := frame s} := rfl
  exact effAmbient.trans same

end Libp2p.AppStream.ARM64
