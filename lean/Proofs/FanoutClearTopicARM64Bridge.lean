import Proofs.FanoutClearTopicARM64Loop

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def callStart (base : Addr) (s t : State) (n : Nat) : State :=
  (compared base s t n).setPC (site base 11)

def writtenIndices (s : State) (m : Memory) (n : Nat) : Memory :=
  (m.write64 (slot s 6) (BitVec.ofNat 64 n)).write64 (slot s 7) (BitVec.ofNat 64 (input s).topic)

def prepared1 (base : Addr) (s t : State) (n : Nat) : State :=
  ((callStart base s t n).setMem (writtenIndices s t.mem n)).setPC (site base 12)

def prepared2 (base : Addr) (s t : State) (n : Nat) : State :=
  ((prepared1 base s t n).writeReg64 .x0 (input s).state).setPC (site base 13)

def prepared3 (base : Addr) (s t : State) (n : Nat) : State :=
  ((prepared2 base s t n).writeReg64 x1 (slot s 6)).setPC (site base 14)

def prepared4 (base : Addr) (s t : State) (n : Nat) : State :=
  ((prepared3 base s t n).writeReg64 x2 (slot s 8)).setPC (site base 15)

def called (base : Addr) (s t : State) (n : Nat) : State :=
  ((prepared4 base s t n).writeReg64 .lr (resume base)).setPC (leaf base)

theorem indicesAgree {s : State} (m : Memory) (n : Nat) {p : Addr} {len : Nat}
    (apart : Disjoint p len (frame s) 80) : Agree (writtenIndices s m n) m p len :=
  ((show Agree m m p len from fun _ _ => rfl).write64
    (fun a kept touched => apart a kept (subspan (by decide : 48+8 ≤ 80) touched))).write64
      (fun a kept touched => apart a kept (subspan (by decide : 56+8 ≤ 80) touched))

theorem preparedImage {base : Addr} {s t : State} {n : Nat} (e : Entry base s) (h : Header base s t n) :
    HasImage base (writtenIndices s t.mem n) :=
  wrapperImage (indicesAgree _ _ (fun a code stack => e.frameCode a stack code)) (loopImage e h)

theorem activeCanWrite {s : State} (n : Nat) (a : Addr) (width : Nat) :
    (activeMemory s n).canWrite a width = s.mem.canWrite a width := by
  have noWriteFlags (m : Memory) (b v : Addr) : (m.write64 b v).canWrite a width = m.canWrite a width := by
    simp only [Memory.write64, Memory.canWrite, VarintLength.ARM64.write8_allPerm]
  unfold activeMemory
  split <;>
    simp only [noWriteFlags, writeWords_canWrite, spilled]

theorem writeIndices {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) :
    Step base (callStart base s t n) (prepared1 base s t n) (access base s n 11) := by
  let r := callStart base s t n
  have aligned : r.spAligned = true := frameAligned (t := r) h.stack e.stackExtent e.stackAligned
  have sp : r.sp = frame s := h.stack
  have register21 : r.readReg64 x21 = BitVec.ofNat 64 n := h.peerIndex
  have register22 : r.readReg64 x22 = BitVec.ofNat 64 (input s).topic := h.topicIndex
  have pc : r.pc = site base 11 := rfl
  have edge : observed r instructions[11]! = access base s n 11 := by
    change (r.pc, [((evalAddrMode r (.Offset .sp 48)).1, 8, true),
      ((evalAddrMode r (.Offset .sp 48)).1 + 8, 8, true)]) = _
    simp [pc, access, evalAddrMode, State.readReg64, State.readReg, sp, slot, address, BitVec.add_assoc]
  have stack : ∀ i : Fin 9, r.mem.canWrite (slot s i.val) 8 = true := by
    intro i
    change t.mem.canWrite (slot s i.val) 8 = true
    rw [h.memory, activeCanWrite]
    exact e.stackWritable i
  have allowed : granted r instructions[11]! := by
    refine ⟨?_, fun _ => aligned⟩
    intro a width write seen
    change (a,width,write) ∈ (observed r instructions[11]!).2 at seen
    rw [edge] at seen
    simp only [access, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
    rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stack 6
    · exact stack 7
  have code : HasImage base r.mem := by change HasImage base t.mem; exact loopImage e h
  have live : r.status = .Running := h.running
  have run := wrapperStep 11 code live pc allowed
  change Step base r ((program base).evalInst instructions[11]! r) (observed r instructions[11]!) at run
  rw [edge] at run
  have effect : (program base).evalInst instructions[11]! r = prepared1 base s t n := by
    change (program base).evalInst (.stp .W64 x21 x22 (.Offset .sp 48)) r = _
    have w0 : r.mem.canWrite (r.sp + 48#64) 8 = true := by
      rw [sp]
      exact stack 6
    have w1 : r.mem.canWrite (r.sp + 48#64 + 8#64) 8 = true := by
      rw [sp, BitVec.add_assoc]
      exact stack 7
    rw [stackPair base r 48 x21 x22 aligned w0 w1, register21, register22, sp]
    have next : r.pc + 4#64 = site base 12 := by
      rw [pc]
      simp [site, address, BitVec.add_assoc]
    simp [prepared1, writtenIndices, slot, address, BitVec.add_assoc, State.advancePC,
      State.setMem, State.setPC, next, r]
    rfl
  rwa [effect] at run


theorem selectState {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) :
    Step base (prepared1 base s t n) (prepared2 base s t n) (access base s n 12) := by
  have live : (prepared1 base s t n).status = .Running := h.running
  have code : HasImage base (prepared1 base s t n).mem := by
    change HasImage base (writtenIndices s t.mem n)
    exact preparedImage e h
  have step := wrapperStep (s := prepared1 base s t n) 12 code live rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base (prepared1 base s t n) ((program base).evalInst instructions[12]! (prepared1 base s t n))
    (observed (prepared1 base s t n) instructions[12]!) at step
  have effect : (program base).evalInst instructions[12]! (prepared1 base s t n) = prepared2 base s t n := by
    change (program base).evalInst (.logicalShift .W64 .ORR .x0 .xzr x19 .LSL 0) (prepared1 base s t n) = _
    have value : (prepared1 base s t n).readReg64 x19 = (input s).state := h.state
    change (((prepared1 base s t n).writeReg64 .x0
      (evalLogical .W64 .ORR (0#64) (shiftVal .W64 ((prepared1 base s t n).readReg64 x19) .LSL 0) (prepared1 base s t n).pstate).1).advancePC) = _
    rw [value]
    simp [shiftVal, shift64, evalLogical, prepared2, prepared1, State.advancePC,
      State.setPC, State.setMem, State.writeReg64, State.writeReg, site, address, BitVec.add_assoc]
  rw [effect] at step
  exact step

theorem selectIndices {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) :
    Step base (prepared2 base s t n) (prepared3 base s t n) (access base s n 13) := by
  have live : (prepared2 base s t n).status = .Running := h.running
  have code : HasImage base (prepared2 base s t n).mem := by
    change HasImage base (writtenIndices s t.mem n)
    exact preparedImage e h
  have step := wrapperStep (s := prepared2 base s t n) 13 code live rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base (prepared2 base s t n) ((program base).evalInst instructions[13]! (prepared2 base s t n))
    (observed (prepared2 base s t n) instructions[13]!) at step
  have effect : (program base).evalInst instructions[13]! (prepared2 base s t n) = prepared3 base s t n := by
    change (program base).evalInst (.addSubImm .W64 .ADD x1 .sp 48 false) (prepared2 base s t n) = _
    simp [Program.evalInst,execInstWithSvc, prepared3, prepared2, prepared1, State.readReg64, State.readReg,
      State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, evalAddSub, AddWithCarry64,
      BitVec.setWidth_add, site, address, BitVec.add_assoc, slot]
    have sp : (callStart base s t n).sp = frame s := h.stack
    rw [sp, BitVec.add_comm]
  rw [effect] at step
  exact step

theorem selectResult {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) :
    Step base (prepared3 base s t n) (prepared4 base s t n) (access base s n 14) := by
  have live : (prepared3 base s t n).status = .Running := h.running
  have code : HasImage base (prepared3 base s t n).mem := by
    change HasImage base (writtenIndices s t.mem n)
    exact preparedImage e h
  have step := wrapperStep (s := prepared3 base s t n) 14 code live rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base (prepared3 base s t n) ((program base).evalInst instructions[14]! (prepared3 base s t n))
    (observed (prepared3 base s t n) instructions[14]!) at step
  have effect : (program base).evalInst instructions[14]! (prepared3 base s t n) = prepared4 base s t n := by
    change (program base).evalInst (.addSubImm .W64 .ADD x2 .sp 64 false) (prepared3 base s t n) = _
    simp [Program.evalInst,execInstWithSvc, prepared4, prepared3, prepared2, prepared1,
      State.readReg64, State.readReg, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem,
      evalAddSub, AddWithCarry64, BitVec.setWidth_add, site, address, BitVec.add_assoc, slot]
    have sp : (callStart base s t n).sp = frame s := h.stack
    rw [sp, BitVec.add_comm 64#64]
  rw [effect] at step
  exact step

theorem enterLeaf {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) :
    Step base (prepared4 base s t n) (called base s t n) (access base s n 15) := by
  have live : (prepared4 base s t n).status = .Running := h.running
  have code : HasImage base (prepared4 base s t n).mem := by
    change HasImage base (writtenIndices s t.mem n)
    exact preparedImage e h
  have step := wrapperStep (s := prepared4 base s t n) 15 code live rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base (prepared4 base s t n) ((program base).evalInst instructions[15]! (prepared4 base s t n))
    (observed (prepared4 base s t n) instructions[15]!) at step
  have effect : (program base).evalInst instructions[15]! (prepared4 base s t n) = called base s t n := by
    change (program base).evalInst (.bl (-18300)) (prepared4 base s t n) = _
    simp [Program.evalInst,execInstWithSvc, called, prepared4, State.writeReg64, State.writeReg,
      State.setPC, site, address, resume, BitVec.add_assoc]
    have jump : (18446744073709533316#64) = (-18300#64) := by decide +kernel
    have target := call_target base
    rw [← jump, BitVec.add_assoc] at target
    exact target
  rw [effect] at step
  exact step

theorem bridge {base : Addr} {s t : State} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (inside : n < (input s).peers) :
    Retires base ([8,9,10,11,12,13,14,15].map (access base s n)) t (called base s t n) := by
  have branch : Step base (compared base s t n) (callStart base s t n) (access base s n 10) := by
    simpa [inside, callStart] using branchAtHeader e h
  exact .next (loadPeerCount e h) <| .next (comparePeerCount e h) <| .next branch <|
    .next (writeIndices e h) <| .next (selectState e h) <| .next (selectIndices e h) <|
    .next (selectResult e h) <| .next (enterLeaf e h) (.done _)

end Libp2p.FanoutClearTopic.ARM64
