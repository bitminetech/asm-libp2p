import Proofs.StreamAppendARM64Prefix
import Proofs.StreamAppendARM64Memory

namespace Libp2p.StreamAppend.ARM64

open Arm64
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 7000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def routeTrace (base : Word) (i : Input) : List Access :=
  (8 :: (if i.queue.isEmpty then [9,10] else [11,12])).map (eventAt base i)

def linkedMemory (i : Input) (m : Memory) : Memory :=
  m.write64 (updatedLink i) i.incoming.offset

structure LinkReady (base : Word) (i : Input) (s t u : State) : Prop where
  run : Retires base (routeTrace base i) t u
  pc : u.pc = site base 13
  live : u.status = s.status
  memory : u.mem = linkedMemory i s.mem
  offset : u.readReg64 x1 = i.incoming.offset
  slot : u.readReg64 x2 = i.slot
  length : u.readReg64 x4 = incomingLength i
  count : u.readReg64 x6 = oldCount i
  stack : u.sp = s.sp
  registers : PreservedRegs s u
  ambientEq : ambient u = ambient s
  trace : u.trace = s.trace

theorem branch {base : Word} {i : Input} {s t : State} (e : Entry base i s) (p : Prefix base i s t) :
    ∃ u, LinkReady base i s t u := by
  have selected := p.selected.trans (queueEmpty e.wellFormed)
  have member : (updatedLink i, i.incoming.offset) ∈ writes i := List.mem_cons_self
  have entry := imageAtInitial e p.memory
  have writable := e.canWrite _ member
  have imageNext : HasImage base (linkedMemory i s.mem) := imageAfterWrite e e.loaded member
  have live := p.live.trans e.running
  have condition : granted t instructions[8]! := ⟨by simp [(show (8 : Fin 18).val = 8 from rfl), instructions, observed, WantsPartial.ARM64.observed], trivial⟩
  have event8 : observed t instructions[8]! = eventAt base i 8 :=
    congrArg (fun pc => (pc, [])) p.pc
  cases lastCase : i.queue.getLast? with
  | none =>
    have empty : i.queue = [] := List.getLast?_eq_none_iff.mp lastCase
    have pick : t.pstate.z = true := by simpa [empty] using selected
    have link : updatedLink i = i.slot + 88#64 := by simp [updatedLink, lastCase, address, headOffset]
    let a := t.advancePC
    let b := store a (updatedLink i) i.incoming.offset
    let u := b.setPC (site base 13)
    have r8 : Retired base t a (eventAt base i 8) := by
      apply atInstruction 8 live p.pc entry condition event8
      simp [effect, pick, a]
    have pc9 : a.pc = site base 9 := by
      change t.pc + 4#64 = _
      rw [p.pc]
      simp [site, BitVec.add_assoc]
    have wr9 : granted a instructions[9]! := by
      apply storeGrant a x1 2 88
      change a.mem.canWrite (a.readReg64 x2 + 88#64) 8 = true
      rw [show a.mem = t.mem from rfl, p.memory, show a.readReg64 x2 = i.slot from p.slot, ← link]
      exact writable
    have r9 : Retired base a b (eventAt base i 9) := by
      apply atInstruction (s := a) 9 live pc9 entry wr9
      · change (a.pc, [(a.readReg64 x2 + 88#64, 8, true)]) = _
        rw [pc9, show a.readReg64 x2 = i.slot from p.slot, ← link]
        rfl
      · change store a (a.readReg64 x2 + 88#64) (a.readReg64 x1) = _
        rw [show a.readReg64 x2 = i.slot from p.slot, show a.readReg64 x1 = i.incoming.offset from p.offset, ← link]
    have pc10 : b.pc = site base 10 := by
      change a.pc + 4#64 = _
      rw [pc9]
      simp [site, BitVec.add_assoc]
    have mem : b.mem = linkedMemory i s.mem := by
      change a.mem.write64 _ _ = _
      rw [show a.mem = t.mem from rfl, p.memory]
      rfl
    have loadedB : HasImage base b.mem := by rw [mem]; exact imageNext
    have r10 : Retired base b u (eventAt base i 10) := by
      apply atInstruction (s := b) 10 live pc10 loadedB ⟨by simp [(show (10 : Fin 18).val = 10 from rfl), instructions, observed, WantsPartial.ARM64.observed], trivial⟩
      · exact congrArg (fun pc => (pc, [])) pc10
      · change b.setPC (b.pc + 12#64) = _
        rw [pc10]
        simp [u, site, BitVec.add_assoc]
    refine ⟨u, ⟨?_, rfl, p.live, mem, p.offset, p.slot, p.length, p.count, p.stack,
      p.registers, p.ambientEq, p.trace⟩⟩
    simpa only [routeTrace, empty, List.isEmpty_nil, if_true, List.map_cons, List.map_nil] using
      Retires.next r8 (Retires.next r9 (Retires.next r10 (Retires.done u)))
  | some lastChunk =>
    have nonempty : i.queue.isEmpty = false := by
      cases q : i.queue <;> simp_all
    have pick : t.pstate.z = false := selected.trans nonempty
    have link : updatedLink i = i.state + lastChunk.offset := by
      simp [updatedLink, lastCase, nextOffset, address]
    have lastOffset : t.readReg64 x3 = lastChunk.offset := by
      rw [p.tail]
      simp [last, lastCase]
    let a := t.setPC (site base 11)
    let b := put a x3 (updatedLink i)
    let u := store b (updatedLink i) i.incoming.offset
    have r8 : Retired base t a (eventAt base i 8) := by
      apply atInstruction 8 live p.pc entry condition event8
      simp [effect, pick, a, p.pc, site, BitVec.add_assoc]
    have pc11 : a.pc = site base 11 := rfl
    have r11 : Retired base a b (eventAt base i 11) := by
      apply atInstruction (s := a) 11 live pc11 entry ⟨by simp [(show (11 : Fin 18).val = 11 from rfl), instructions, observed, WantsPartial.ARM64.observed], trivial⟩
      · rfl
      · change put a x3 (a.readReg64 .x0 + a.readReg64 x3) = _
        rw [show a.readReg64 .x0 = i.state from p.state, show a.readReg64 x3 = lastChunk.offset from lastOffset, ← link]
    have pc12 : b.pc = site base 12 := by
      change a.pc + 4#64 = _
      rw [pc11]
      simp [site, BitVec.add_assoc]
    have bLink : b.readReg64 x3 = updatedLink i := rfl
    have wr12 : granted b instructions[12]! := by
      apply storeGrant b x1 3 0
      change b.mem.canWrite (b.readReg64 x3 + 0#64) 8 = true
      rw [show b.mem = t.mem from rfl, p.memory, bLink, BitVec.add_zero]
      exact writable
    have r12 : Retired base b u (eventAt base i 12) := by
      apply atInstruction (s := b) 12 live pc12 entry wr12
      · change (b.pc, [(b.readReg64 x3 + 0#64, 8, true)]) = _
        rw [pc12, bLink, BitVec.add_zero]
        rfl
      · change store b (b.readReg64 x3 + 0#64) (b.readReg64 x1) = _
        rw [bLink, BitVec.add_zero, show b.readReg64 x1 = i.incoming.offset from p.offset]
    have pc13 : u.pc = site base 13 := by
      change b.pc + 4#64 = _
      rw [pc12]
      simp [site, BitVec.add_assoc]
    have mem : u.mem = linkedMemory i s.mem := by
      change b.mem.write64 _ _ = _
      rw [show b.mem = t.mem from rfl, p.memory]
      rfl
    refine ⟨u, ⟨?_, pc13, p.live, mem, p.offset, p.slot, p.length, p.count, p.stack,
      ?_, p.ambientEq, p.trace⟩⟩
    · simpa only [routeTrace, nonempty, Bool.false_eq_true, if_false, List.map_cons, List.map_nil] using
        Retires.next r8 (Retires.next r11 (Retires.next r12 (Retires.done u)))
    · intro n fixed
      have notThree : n ≠ 3#5 := fun h => fixed (by simp [h])
      simpa [u,b,a,store,put,x3,State.readReg64,State.writeReg64,State.advancePC,State.setPC,
        State.setMem,RegFile.read,RegFile.write,notThree] using p.registers n fixed

end Libp2p.StreamAppend.ARM64
