import Proofs.StreamAppendARM64Steps

namespace Libp2p.StreamAppend.ARM64

open Arm64
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def prefixTrace (base : Word) (i : Input) : List Access :=
  (List.range 8).map (eventAt base i)

def oldCount (i : Input) : Word := BitVec.ofNat 64 (pending i.queue)
def incomingLength (i : Input) : Word := BitVec.ofNat 64 i.incoming.length

structure Prefix (base : Word) (i : Input) (s t : State) : Prop where
  run : Retires base (prefixTrace base i) s t
  pc : t.pc = site base 8
  live : t.status = s.status
  memory : t.mem = s.mem
  state : t.readReg64 .x0 = i.state
  offset : t.readReg64 x1 = i.incoming.offset
  slot : t.readReg64 x2 = i.slot
  tail : t.readReg64 x3 = last i.queue
  length : t.readReg64 x4 = incomingLength i
  count : t.readReg64 x6 = oldCount i
  selected : t.pstate.z = (last i.queue == noneOffset)
  stack : t.sp = s.sp
  registers : PreservedRegs s t
  ambientEq : ambient t = ambient s
  trace : t.trace = s.trace

theorem runPrefix {base : Word} {i : Input} {s : State} (e : Entry base i s) :
    ∃ t, Prefix base i s t := by
  let a0 := s
  let a1 := put a0 x2 i.stream
  let a2 := put a1 x1 i.incoming.offset
  let a3 := put a2 x2 i.slot
  let a4 := put a3 x5 (i.state + i.incoming.offset)
  let a5 := put a4 x3 (last i.queue)
  let a6 := put a5 x6 (oldCount i)
  let a7 := put a6 x4 (incomingLength i)
  let a8 := (a7.setPState (AddWithCarry64 (last i.queue) 1 false).2).advancePC
  obtain ⟨hn, ht⟩ := e.wellFormed.query
  have q0 : s.mem.read64 i.query = i.stream := e.words ▸ hn
  have q1 : s.mem.read64 (address i.query 8) = i.incoming.offset := e.words ▸ ht
  have oldTail : s.mem.read64 (tailWord i) = last i.queue := e.words ▸ e.wellFormed.tail
  have oldBytes : s.mem.read64 (countWord i) = oldCount i := e.words ▸ e.wellFormed.bytes
  have incoming : s.mem.read64 (chunkLength i) = incomingLength i :=
    e.words ▸ (e.wellFormed.lengths i.incoming (by simp)).1
  obtain ⟨state, query⟩ := e.arguments
  change s.regs.regs (0#5) = i.state at state
  change s.regs.regs (1#5) = i.query at query
  change s.mem.read64 (i.query + 8#64) = i.incoming.offset at q1
  change s.mem.read64 (i.state + i.stream + 96#64) = last i.queue at oldTail
  change s.mem.read64 (i.state + i.stream + 104#64) = oldCount i at oldBytes
  change s.mem.read64 (i.state + i.incoming.offset + 8#64) = incomingLength i at incoming
  have pc0 : a0.pc = site base 0 := by
    simp [a0,
      put, State.advancePC, State.writeReg64, State.setPState, e.pc, site, BitVec.add_assoc]
  have pc1 : a1.pc = site base 1 := by
    simp [a1, a0,
      put, State.advancePC, State.writeReg64, State.setPState, e.pc, site, BitVec.add_assoc]
  have pc2 : a2.pc = site base 2 := by
    simp [a2, a0, a1,
      put, State.advancePC, State.writeReg64, State.setPState, e.pc, site, BitVec.add_assoc]
  have pc3 : a3.pc = site base 3 := by
    simp [a3, a0, a1, a2,
      put, State.advancePC, State.writeReg64, State.setPState, e.pc, site, BitVec.add_assoc]
  have pc4 : a4.pc = site base 4 := by
    simp [a4, a0, a1, a2, a3,
      put, State.advancePC, State.writeReg64, State.setPState, e.pc, site, BitVec.add_assoc]
  have pc5 : a5.pc = site base 5 := by
    simp [a5, a0, a1, a2, a3, a4,
      put, State.advancePC, State.writeReg64, State.setPState, e.pc, site, BitVec.add_assoc]
  have pc6 : a6.pc = site base 6 := by
    simp [a6, a0, a1, a2, a3, a4, a5,
      put, State.advancePC, State.writeReg64, State.setPState, e.pc, site, BitVec.add_assoc]
  have pc7 : a7.pc = site base 7 := by
    simp [a7, a0, a1, a2, a3, a4, a5, a6,
      put, State.advancePC, State.writeReg64, State.setPState, e.pc, site, BitVec.add_assoc]
  have pc8 : a8.pc = site base 8 := by
    simp [a8, a0, a1, a2, a3, a4, a5, a6, a7,
      put, State.advancePC, State.writeReg64, State.setPState, e.pc, site, BitVec.add_assoc]
  have g0 : granted a0 instructions[0]! := by
    apply loadGrant a0 x2 1 0
    simpa [a0, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
      State.advancePC, state, query, tailWord, countWord, chunkLength, address, tailOffset, bytesOffset,
      lengthOffset, x1, x2, x3, x4, x5, x6] using e.canRead (i.query) (by simp)
  have r0 : Retired base a0 a1 (eventAt base i 0) := by
    apply atInstruction (s := a0) (n := 0) e.running pc0 e.loaded g0
    · simp [(show (0 : Fin 18).val = 0 from rfl), instructions, observed, WantsPartial.ARM64.observed, evalAddrMode, eventAt, data,
        a0, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, State.advancePC,
        pc0, e.pc, BitVec.add_assoc, site, address, state, query, x1, x2, x3, x4, x5, x6, tailWord,
        countWord, chunkLength, tailOffset, bytesOffset, lengthOffset]
    · simp [(show (0 : Fin 18).val = 0 from rfl), effect, a0, a1, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
        State.advancePC, state, query, q0, q1, oldTail, oldBytes, incoming,
        tailWord, countWord, chunkLength, address, tailOffset, bytesOffset, lengthOffset,
        Input.slot, x1, x2, x3, x4, x5, x6]
  have g1 : granted a1 instructions[1]! := by
    apply loadGrant a1 x1 1 8
    simpa [a0, a1, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
      State.advancePC, state, query, tailWord, countWord, chunkLength, address, tailOffset, bytesOffset,
      lengthOffset, x1, x2, x3, x4, x5, x6] using e.canRead (address i.query 8) (by simp)
  have r1 : Retired base a1 a2 (eventAt base i 1) := by
    apply atInstruction (s := a1) (n := 1) e.running pc1 e.loaded g1
    · simp [(show (1 : Fin 18).val = 1 from rfl), instructions, observed, WantsPartial.ARM64.observed, evalAddrMode, eventAt, data,
        a0, a1, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, State.advancePC,
        pc1, e.pc, BitVec.add_assoc, site, address, state, query, x1, x2, x3, x4, x5, x6, tailWord,
        countWord, chunkLength, tailOffset, bytesOffset, lengthOffset]
    · simp [(show (1 : Fin 18).val = 1 from rfl), effect, a0, a1, a2, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
        State.advancePC, state, query, q0, q1, oldTail, oldBytes, incoming,
        tailWord, countWord, chunkLength, address, tailOffset, bytesOffset, lengthOffset,
        Input.slot, x1, x2, x3, x4, x5, x6]
  have g2 : granted a2 instructions[2]! := ⟨by simp [Fin.val_ofNat, instructions, observed, WantsPartial.ARM64.observed], trivial⟩
  have r2 : Retired base a2 a3 (eventAt base i 2) := by
    apply atInstruction (s := a2) (n := 2) e.running pc2 e.loaded g2
    · simp [(show (2 : Fin 18).val = 2 from rfl), instructions, observed, WantsPartial.ARM64.observed, evalAddrMode, eventAt, data,
        a0, a1, a2, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, State.advancePC,
        pc2, e.pc, BitVec.add_assoc, site, address, state, query, x1, x2, x3, x4, x5, x6, tailWord,
        countWord, chunkLength, tailOffset, bytesOffset, lengthOffset]
    · simp [(show (2 : Fin 18).val = 2 from rfl), effect, a0, a1, a2, a3, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
        State.advancePC, state, query, q0, q1, oldTail, oldBytes, incoming,
        tailWord, countWord, chunkLength, address, tailOffset, bytesOffset, lengthOffset,
        Input.slot, x1, x2, x3, x4, x5, x6]
  have g3 : granted a3 instructions[3]! := ⟨by simp [Fin.val_ofNat, instructions, observed, WantsPartial.ARM64.observed], trivial⟩
  have r3 : Retired base a3 a4 (eventAt base i 3) := by
    apply atInstruction (s := a3) (n := 3) e.running pc3 e.loaded g3
    · simp [(show (3 : Fin 18).val = 3 from rfl), instructions, observed, WantsPartial.ARM64.observed, evalAddrMode, eventAt, data,
        a0, a1, a2, a3, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, State.advancePC,
        pc3, e.pc, BitVec.add_assoc, site, address, state, query, x1, x2, x3, x4, x5, x6, tailWord,
        countWord, chunkLength, tailOffset, bytesOffset, lengthOffset]
    · simp [(show (3 : Fin 18).val = 3 from rfl), effect, a0, a1, a2, a3, a4, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
        State.advancePC, state, query, q0, q1, oldTail, oldBytes, incoming,
        tailWord, countWord, chunkLength, address, tailOffset, bytesOffset, lengthOffset,
        Input.slot, x1, x2, x3, x4, x5, x6]
  have g4 : granted a4 instructions[4]! := by
    apply loadGrant a4 x3 2 96
    simpa [a0, a1, a2, a3, a4, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
      State.advancePC, state, query, tailWord, countWord, chunkLength, address, tailOffset, bytesOffset,
      lengthOffset, x1, x2, x3, x4, x5, x6] using e.canRead (tailWord i) (by simp)
  have r4 : Retired base a4 a5 (eventAt base i 4) := by
    apply atInstruction (s := a4) (n := 4) e.running pc4 e.loaded g4
    · simp [(show (4 : Fin 18).val = 4 from rfl), instructions, observed, WantsPartial.ARM64.observed, evalAddrMode, eventAt, data,
        a0, a1, a2, a3, a4, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, State.advancePC,
        pc4, e.pc, BitVec.add_assoc, site, address, state, query, x1, x2, x3, x4, x5, x6, tailWord,
        countWord, chunkLength, tailOffset, bytesOffset, lengthOffset]
    · simp [(show (4 : Fin 18).val = 4 from rfl), effect, a0, a1, a2, a3, a4, a5, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
        State.advancePC, state, query, q0, q1, oldTail, oldBytes, incoming,
        tailWord, countWord, chunkLength, address, tailOffset, bytesOffset, lengthOffset,
        Input.slot, x1, x2, x3, x4, x5, x6]
  have g5 : granted a5 instructions[5]! := by
    apply loadGrant a5 x6 2 104
    simpa [a0, a1, a2, a3, a4, a5, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
      State.advancePC, state, query, tailWord, countWord, chunkLength, address, tailOffset, bytesOffset,
      lengthOffset, x1, x2, x3, x4, x5, x6] using e.canRead (countWord i) (by simp)
  have r5 : Retired base a5 a6 (eventAt base i 5) := by
    apply atInstruction (s := a5) (n := 5) e.running pc5 e.loaded g5
    · simp [(show (5 : Fin 18).val = 5 from rfl), instructions, observed, WantsPartial.ARM64.observed, evalAddrMode, eventAt, data,
        a0, a1, a2, a3, a4, a5, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, State.advancePC,
        pc5, e.pc, BitVec.add_assoc, site, address, state, query, x1, x2, x3, x4, x5, x6, tailWord,
        countWord, chunkLength, tailOffset, bytesOffset, lengthOffset]
    · simp [(show (5 : Fin 18).val = 5 from rfl), effect, a0, a1, a2, a3, a4, a5, a6, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
        State.advancePC, state, query, q0, q1, oldTail, oldBytes, incoming,
        tailWord, countWord, chunkLength, address, tailOffset, bytesOffset, lengthOffset,
        Input.slot, x1, x2, x3, x4, x5, x6]
  have g6 : granted a6 instructions[6]! := by
    apply loadGrant a6 x4 5 8
    simpa [a0, a1, a2, a3, a4, a5, a6, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
      State.advancePC, state, query, tailWord, countWord, chunkLength, address, tailOffset, bytesOffset,
      lengthOffset, x1, x2, x3, x4, x5, x6] using e.canRead (chunkLength i) (by simp)
  have r6 : Retired base a6 a7 (eventAt base i 6) := by
    apply atInstruction (s := a6) (n := 6) e.running pc6 e.loaded g6
    · simp [(show (6 : Fin 18).val = 6 from rfl), instructions, observed, WantsPartial.ARM64.observed, evalAddrMode, eventAt, data,
        a0, a1, a2, a3, a4, a5, a6, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, State.advancePC,
        pc6, e.pc, BitVec.add_assoc, site, address, state, query, x1, x2, x3, x4, x5, x6, tailWord,
        countWord, chunkLength, tailOffset, bytesOffset, lengthOffset]
    · simp [(show (6 : Fin 18).val = 6 from rfl), effect, a0, a1, a2, a3, a4, a5, a6, a7, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
        State.advancePC, state, query, q0, q1, oldTail, oldBytes, incoming,
        tailWord, countWord, chunkLength, address, tailOffset, bytesOffset, lengthOffset,
        Input.slot, x1, x2, x3, x4, x5, x6]
  have g7 : granted a7 instructions[7]! := ⟨by simp [Fin.val_ofNat, instructions, observed, WantsPartial.ARM64.observed], trivial⟩
  have r7 : Retired base a7 a8 (eventAt base i 7) := by
    apply atInstruction (s := a7) (n := 7) e.running pc7 e.loaded g7
    · simp [(show (7 : Fin 18).val = 7 from rfl), instructions, observed, WantsPartial.ARM64.observed, evalAddrMode, eventAt, data,
        a0, a1, a2, a3, a4, a5, a6, a7, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, State.advancePC,
        pc7, e.pc, BitVec.add_assoc, site, address, state, query, x1, x2, x3, x4, x5, x6, tailWord,
        countWord, chunkLength, tailOffset, bytesOffset, lengthOffset]
    · simp [(show (7 : Fin 18).val = 7 from rfl), effect, a0, a1, a2, a3, a4, a5, a6, a7, a8, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0,
        State.advancePC, state, query, q0, q1, oldTail, oldBytes, incoming,
        tailWord, countWord, chunkLength, address, tailOffset, bytesOffset, lengthOffset,
        Input.slot, x1, x2, x3, x4, x5, x6]
  refine ⟨a8, ⟨?_, pc8, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, cmn_zero _, rfl, ?_, rfl, rfl⟩⟩
  · exact .next r0 (.next r1 (.next r2 (.next r3 (.next r4 (.next r5 (.next r6 (.next r7 (.done _))))))))
  all_goals try first | exact state | rfl
  intro r fixed
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at fixed
  simp [a8,a7,a6,a5,a4,a3,a2,a1,a0,put,State.readReg64,State.writeReg64,State.advancePC,
    State.setPState,RegFile.read,RegFile.write,x1,x2,x3,x4,x5,x6, fixed.1, fixed.2.1, fixed.2.2.1, fixed.2.2.2.1,
    fixed.2.2.2.2.1, fixed.2.2.2.2.2.1, fixed.2.2.2.2.2.2]

end Libp2p.StreamAppend.ARM64
