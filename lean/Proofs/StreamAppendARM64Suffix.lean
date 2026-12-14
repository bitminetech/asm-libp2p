import Proofs.StreamAppendARM64Branch

namespace Libp2p.StreamAppend.ARM64

open Arm64
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def suffixTrace (base : Word) (i : Input) : List Access :=
  [13,14,15,16,17].map (eventAt base i)

structure Completed (base : Word) (i : Input) (s u t : State) : Prop where
  run : Retires base (suffixTrace base i) u t
  pc : t.pc = s.readReg64 .lr
  live : t.status = s.status
  result : t.readReg64 .x0 = 0
  memory : t.mem = referenceMemory i s.mem
  stack : t.sp = s.sp
  registers : PreservedRegs s t
  ambientEq : ambient t = ambient s
  trace : t.trace = s.trace

theorem suffix {base : Word} {i : Input} {s before a : State}
    (e : Entry base i s) (l : LinkReady base i s before a) :
    ∃ t, Completed base i s a t := by
  let b := store a (tailWord i) i.incoming.offset
  let c := put b x6 (oldCount i + incomingLength i)
  let d := store c (countWord i) (oldCount i + incomingLength i)
  let f := put d .x0 0
  let t := f.setPC (s.readReg64 .lr)
  have sum : oldCount i + incomingLength i = BitVec.ofNat 64 (pending (reference i)) := by
    rw [pendingAppend i e.wellFormed, BitVec.ofNat_add]
    rfl
  have linkWrite : (updatedLink i, i.incoming.offset) ∈ writes i := by simp [writes]
  have tailWrite : (tailWord i, i.incoming.offset) ∈ writes i := by simp [writes, tailWord]
  have countWrite : (countWord i, BitVec.ofNat 64 (pending (reference i))) ∈ writes i := by
    simp [writes, countWord]
  have live := l.live.trans e.running
  have loadA : HasImage base a.mem := by
    rw [l.memory]
    exact imageAfterWrite (base := base) (i := i) (s := s) (m := s.mem) (w := (updatedLink i, i.incoming.offset)) e e.loaded linkWrite
  have loadB : HasImage base b.mem := by
    change HasImage base (a.mem.write64 (tailWord i) i.incoming.offset)
    exact imageAfterWrite (base := base) (i := i) (s := s) (m := a.mem) (w := (tailWord i, i.incoming.offset)) e loadA tailWrite
  have loadD : HasImage base d.mem := by
    change HasImage base (b.mem.write64 (countWord i) (oldCount i + incomingLength i))
    rw [sum]
    exact imageAfterWrite (base := base) (i := i) (s := s) (m := b.mem) (w := (countWord i, BitVec.ofNat 64 (pending (reference i)))) e loadB countWrite
  have pc14 : b.pc = site base 14 := by
    change a.pc + 4#64 = _
    rw [l.pc]
    simp [site, BitVec.add_assoc]
  have pc15 : c.pc = site base 15 := by
    change b.pc + 4#64 = _
    rw [pc14]
    simp [site, BitVec.add_assoc]
  have pc16 : d.pc = site base 16 := by
    change c.pc + 4#64 = _
    rw [pc15]
    simp [site, BitVec.add_assoc]
  have pc17 : f.pc = site base 17 := by
    change d.pc + 4#64 = _
    rw [pc16]
    simp [site, BitVec.add_assoc]
  have r13 : Retired base a b (eventAt base i 13) := by
    apply atInstruction (s := a) 13 live l.pc loadA
    · apply storeGrant a x1 2 96
      rw [l.slot, l.memory]
      exact (canWriteAfter _ _ _ _).trans (e.canWrite _ tailWrite)
    · change (a.pc, [(a.readReg64 x2 + 96#64,8,true)]) = _
      rw [l.pc, l.slot]
      rfl
    · change store a (a.readReg64 x2 + 96#64) (a.readReg64 x1) = _
      rw [l.slot, l.offset]
      rfl
  have r14 : Retired base b c (eventAt base i 14) := by
    apply atInstruction (s := b) 14 live pc14 loadB
    · exact ⟨by simp [(show (14 : Fin 18).val = 14 from rfl), instructions, observed, WantsPartial.ARM64.observed], trivial⟩
    · exact congrArg (fun pc => (pc, ([] : List (Word × Nat × Bool)))) pc14
    · change put b x6 (b.readReg64 x6 + b.readReg64 x4) = _
      rw [show b.readReg64 x6 = oldCount i from l.count, show b.readReg64 x4 = incomingLength i from l.length]
  have cSlot : c.readReg64 x2 = i.slot := l.slot
  have cCount : c.readReg64 x6 = oldCount i + incomingLength i := rfl
  have r15 : Retired base c d (eventAt base i 15) := by
    apply atInstruction (s := c) 15 live pc15 loadB
    · apply storeGrant c x6 2 104
      rw [cSlot]
      change (a.mem.write64 (tailWord i) i.incoming.offset).canWrite (countWord i) 8 = true
      rw [canWriteAfter, l.memory]
      exact (canWriteAfter _ _ _ _).trans (e.canWrite _ countWrite)
    · change (c.pc, [(c.readReg64 x2 + 104#64,8,true)]) = _
      rw [pc15, cSlot]
      rfl
    · change store c (c.readReg64 x2 + 104#64) (c.readReg64 x6) = _
      rw [cSlot, cCount]
      rfl
  have r16 : Retired base d f (eventAt base i 16) := by
    apply atInstruction (s := d) 16 live pc16 loadD
    · exact ⟨by simp [(show (16 : Fin 18).val = 16 from rfl), instructions, observed, WantsPartial.ARM64.observed], trivial⟩
    · exact congrArg (fun pc => (pc, ([] : List (Word × Nat × Bool)))) pc16
    · rfl
  have r17 : Retired base f t (eventAt base i 17) := by
    apply atInstruction (s := f) 17 live pc17 loadD
    · exact ⟨by simp [(show (17 : Fin 18).val = 17 from rfl), instructions, observed, WantsPartial.ARM64.observed], trivial⟩
    · exact congrArg (fun pc => (pc, ([] : List (Word × Nat × Bool)))) pc17
    · change f.setPC (f.readReg64 .lr) = _
      rw [show f.readReg64 .lr = a.readReg64 .lr from rfl]
      exact congrArg f.setPC (l.registers 30 (by decide))
  refine ⟨t, ⟨.next r13 (.next r14 (.next r15 (.next r16 (.next r17 (.done _))))),
    rfl, l.live, rfl, ?_, l.stack, ?_, l.ambientEq, l.trace⟩⟩
  · change (a.mem.write64 (tailWord i) i.incoming.offset).write64 (countWord i)
      (oldCount i + incomingLength i) = _
    rw [l.memory, sum]
    rfl
  · intro n keep
    have keep0 : n ≠ 0#5 := fun eq => keep (by simp [eq])
    have keep6 : n ≠ 6#5 := fun eq => keep (by simp [eq])
    simpa [t,f,d,c,b,State.setPC,State.setMem,State.advancePC,State.readReg64,State.writeReg64,
      RegFile.read,RegFile.write,Reg.x0,x6,store,put,keep0,keep6] using l.registers n keep

end Libp2p.StreamAppend.ARM64
