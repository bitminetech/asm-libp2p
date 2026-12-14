import Proofs.OnSentARM64Setup
import Proofs.ConnARM64Equal

namespace Libp2p.OnSent.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem lookupFrame (s : State) :
    Conn.ARM64.frame (calleeEntryState base s) = s.sp - 96 := by
  change s.sp - 48 + 18446744073709551568#64 = s.sp - 96
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem out_in_frame (s : State) {a : Word} (h : Span (stackWord s 4) 8 a) :
    Span (s.sp - 96) 96 a := by
  rw [stackWord_address] at h
  exact subspan (offset := 80) (by decide) h

private theorem input_in_event (s : State) {a : Word} (h : Span (input s + 16) 8 a) :
    Span (input s) eventBytes a := subspan (offset := 16) (by decide) h

theorem low_frame {s : State} {a : Word} (h : Span (s.sp - 96) 48 a) :
    Span (s.sp - 96) 96 a :=
  subspan (offset := 0) (size := 48) (by decide) (by simpa using h)

private theorem output_separate (s : State) : Disjoint (stackWord s 4) 8 (s.sp - 96) 48 := by
  rw [stackWord_address]
  rintro a ⟨i, hi, lhs⟩ ⟨j, hj, rhs⟩
  have same : (s.sp - 96) + BitVec.ofNat 64 (80 + i) =
      (s.sp - 96) + BitVec.ofNat 64 j := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using lhs.symm.trans rhs
  have nat := congrArg BitVec.toNat ((BitVec.add_right_inj (s.sp - 96)).mp same)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 80 + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at nat
  omega

theorem checked_entry {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) : Conn.ARM64.Entry (conn base) (calleeEntryState base s) extent g := by
  let t := calleeEntryState base s
  have hs : t.sp = frame s := rfl
  have mem : t.mem = spent s 4 := (spent_full s).symm
  have nodeEq : Conn.ARM64.node t = node s := rfl
  have inEq : Conn.ARM64.input t = input s + 16 := rfl
  have outEq : Conn.ARM64.output t = stackWord s 4 := rfl
  have lrEq : t.readReg64 .lr = site base 6 := rfl
  have frameEq : Conn.ARM64.frame t = s.sp - 96 := lookupFrame s
  have low : 48 ≤ s.sp.toNat := by have := e.frameExtent; omega
  have spLow := frame_nat s low
  have inNat : (input s + 16).toNat = (input s).toNat + 16 := by
    have cap := e.inputExtent
    unfold eventBytes at cap
    rw [BitVec.toNat_add]
    change ((input s).toNat + 16) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have outNat : (stackWord s 4).toNat = s.sp.toNat - 48 + 32 := by
    have cap := e.frameExtent
    have range := s.sp.isLt
    change (frame s + 32#64).toNat = _
    rw [BitVec.toNat_add, spLow]
    change (s.sp.toNat - 48 + 32) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have handleAgree : Agree t.mem s.mem (input s + 16) 8 := by
    rw [mem]
    exact (spent_agree s 4 e.inputFrame).subspan (offset := 16) (by decide)
  have stateAgree : Agree t.mem s.mem (node s) extent := by
    rw [mem]
    exact spent_agree s 4 e.stateFrame
  have resume : Span base 84 (site base 6) := ⟨24, by decide, rfl⟩
  refine {
    valid := e.valid
    wrapper := ?_
    callee := ?_
    running := e.running
    entryPC := rfl
    alignedStack := ?_
    frameExtent := ?_
    alignedState := e.alignedState
    alignedInput := ?_
    alignedOutput := ?_
    stateExtent := e.stateExtent
    inputExtent := ?_
    outputExtent := ?_
    stackRead := ?_
    stackWrite := ?_
    stateRead := ?_
    inputRead := handleAgree.canRead.trans e.inputRead.1
    outputWrite := ?_
    startWord := ?_
    countWord := ?_
    stateFrame := ?_
    inputFrame := ?_
    outputFrame := outEq ▸ frameEq ▸ output_separate s
    inputState := ?_
    outputState := ?_
    outputInput := ?_
    wrapperFrame := ?_
    calleeFrame := ?_
    codeSeparate := e.codeSeparate
    outputWrapper := ?_
    outputCallee := ?_
    resumeOutside := ?_
    returnOutside := ?_ }
  · intro i
    obtain ⟨align, exec, bytes⟩ := e.lookupCode i
    have agree := (spent_agree s 4 e.lookupFrame).subspan
      (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
    exact ⟨align, (mem ▸ agree.canExec).trans exec, (mem ▸ agree.read32).trans bytes⟩
  · intro i
    obtain ⟨align, exec, bytes⟩ := e.slotCode i
    have agree := (spent_agree s 4 e.slotFrame).subspan
      (offset := 4 * i.val) (size := 4) (by have : i.val < 19 := i.isLt; omega)
    exact ⟨align, (mem ▸ agree.canExec).trans exec, (mem ▸ agree.read32).trans bytes⟩
  · rw [hs, spLow]
    have := e.alignedStack
    omega
  · rw [hs, spLow]
    have := e.frameExtent
    omega
  · rw [inEq, inNat]
    have := e.alignedInput
    omega
  · rw [outEq, outNat]
    have := e.alignedStack
    omega
  · rw [inEq, inNat]
    have h := e.inputExtent
    unfold eventBytes at h
    omega
  · rw [outEq, outNat]
    have := s.sp.isLt
    omega
  · intro i
    rw [frameEq, mem]
    have h := e.stackRead ⟨i.val, by have := i.isLt; omega⟩
    change s.mem.canRead (s.sp - 96 + BitVec.ofNat 64 (8 * i.val)) 8 = true at h
    rw [spent_full]
    unfold spills
    repeat apply MplexHeader.ARM64.Memory.write64_canRead
    exact h
  · intro i
    rw [frameEq, mem, spent_canWrite]
    exact e.stackWrite ⟨i.val, by have := i.isLt; omega⟩
  · intro i hi
    exact (stateAgree.subspan hi).canRead.trans (e.stateRead i hi)
  · rw [outEq, mem, spent_canWrite, stackWord_address]
    exact e.stackWrite 10
  · have h := (stateAgree.subspan (offset := 1296) (size := 8)
      (show 1296 + 8 ≤ extent from by have := e.valid.startAfterHeader; have := e.valid.inState; omega)).read64
    exact h.trans e.startWord
  · have h := (stateAgree.subspan (offset := 1304) (size := 8)
      (show 1304 + 8 ≤ extent from by have := e.valid.startAfterHeader; have := e.valid.inState; omega)).read64
    exact h.trans e.countWord
  · rw [nodeEq, frameEq]
    exact fun p state fr => e.stateFrame p state (low_frame fr)
  · rw [inEq, frameEq]
    exact fun p inp fr => e.inputFrame p (input_in_event s inp) (low_frame fr)
  · rw [inEq, nodeEq]
    exact fun p inp state => e.inputState p (input_in_event s inp) state
  · rw [outEq, nodeEq]
    exact fun p out state => e.stateFrame p state (out_in_frame s out)
  · rw [outEq, inEq]
    exact fun p out inp => e.inputFrame p (input_in_event s inp) (out_in_frame s out)
  · rw [frameEq]
    exact fun p code fr => e.lookupFrame p code (low_frame fr)
  · rw [frameEq]
    exact fun p code fr => e.slotFrame p code (low_frame fr)
  · rw [outEq]
    exact fun p out code => e.lookupFrame p code (out_in_frame s out)
  · rw [outEq]
    exact fun p out code => e.slotFrame p code (out_in_frame s out)
  · intro h
    have other : Disjoint (conn base) 52 (Conn.ARM64.leaf (conn base)) 76 := e.codeSeparate
    exact other _ ⟨44, by decide, rfl⟩ h
  · rw [lrEq]
    exact ⟨e.wrapperLookup _ resume, e.wrapperSlot _ resume⟩

theorem lift_lookup {base : Word} {s t : State} {events : List Access}
    (retired : Conn.ARM64.Retires (conn base) events s t) : Retires base events s t := by
  induction retired with
  | done => exact .done _
  | next step _ ih => exact .next (.callee step) ih

theorem invoke {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    ∃ t, Retires base (Conn.ARM64.fullTrace (conn base) (calleeEntryState base s) g)
      (calleeEntryState base s) t ∧ t.pc = site base 6 ∧
      t.sp = frame s ∧ t.mem = Conn.ARM64.finalMemory (calleeEntryState base s) g ∧
      t.status = .Running ∧ VarintLength.ARM64.ambient t =
        VarintLength.ARM64.ambient (calleeEntryState base s) ∧
      (∀ i : BitVec 5, 19 ≤ i.toNat → t.readReg64 (.gpr i) = (calleeEntryState base s).readReg64 (.gpr i)) := by
  have entry := checked_entry e
  obtain ⟨run, mem, pc, sp, _, _, _⟩ := Conn.ARM64.serial entry
  obtain ⟨t, exactRun, _, effects, _⟩ := Conn.ARM64.equal.reference _ _ _ _ entry
  have same := Conn.ARM64.deterministic e.codeSeparate exactRun run
  have ambient := (Conn.ARM64.effectsExact entry).2
  have status := congrArg State.status ambient
  have live : t.status = .Running := same.symm ▸ status.trans e.running
  exact ⟨t, lift_lookup exactRun, same.symm ▸ pc, same.symm ▸ sp, effects, live,
    same.symm ▸ ambient, fun i h => same.symm ▸ Conn.ARM64.abiExact entry i (by omega)⟩

end Libp2p.OnSent.ARM64
