import Proofs.GsProposalARM64Steps

namespace Libp2p.GsProposal.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open VarintLength.ARM64 (ambient compareFlags compare_carry)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def count (s : State) : Word := v12 s + v13 s
private def firstMemory (s : State) : Memory := s.mem.write64 (output s) (result s).1

private def advance (base : Addr) (i : Nat) (s : State) : State := s.setPC (pcAt base i)

private theorem advance_eval (base : Addr) (i : Nat) (s : State) (pc : s.pc = pcAt base i) :
    s.advancePC = advance base (i + 1) s := by
  change s.setPC (s.pc + 4#64) = _
  rw [pc, pc_next]
  rfl

private def state1 (base : Addr) (s : State) : State :=
  let r := s
  advance base 1 (r.writeReg64 x9 (v12 s))

private def state2 (base : Addr) (s : State) : State :=
  let r := state1 base s
  advance base 2 (r.writeReg64 x10 (v13 s))

private def state3 (base : Addr) (s : State) : State :=
  let r := state2 base s
  advance base 3 (r.writeReg64 x11 (index s))

private def state4 (base : Addr) (s : State) : State :=
  let r := state3 base s
  advance base 4 (r.writeReg64 x9 (count s))

private def state5 (base : Addr) (s : State) : State :=
  let r := state4 base s
  advance base 5 ((r.writeReg64 x9 (count s - index s)).setPState (compareFlags (count s) (index s)))

private def state6 (base : Addr) (s : State) : State :=
  let r := state5 base s
  advance base 6 (r.writeReg64 x9 (BitVec.ofNat 64 (row (chosen s))))

private def state7 (base : Addr) (s : State) : State :=
  let r := state6 base s
  advance base 7 (r.writeReg64 x10 (base + 56))

private def state8 (base : Addr) (s : State) : State :=
  let r := state7 base s
  advance base 8 (r.writeReg64 x10 (literal base (chosen s)))

private def state9 (base : Addr) (s : State) : State :=
  let r := state8 base s
  advance base 9 (r.writeReg64 x11 (result s).1)

private def state10 (base : Addr) (s : State) : State :=
  let r := state9 base s
  advance base 10 (r.writeReg64 x12 (result s).2)

private def state11 (base : Addr) (s : State) : State :=
  let r := state10 base s
  advance base 11 (r.setMem (firstMemory s))

private def state12 (base : Addr) (s : State) : State :=
  let r := state11 base s
  advance base 12 (r.setMem (referenceMemory s))

private def state13 (base : Addr) (s : State) : State :=
  let r := state12 base s
  advance base 13 (r.writeReg64 .x0 0)

private def state14 (base : Addr) (s : State) : State :=
  let r := state13 base s
  r.setPC (s.readReg64 .lr)

private theorem leftOutside {base : Addr} {s : State} (e : Entry base s) :
    Disjoint base 104 (output s) 8 :=
  fun a code output => e.codeSeparate a (subspan (offset := 0) (size := 8) (by decide)
    (by simpa using output)) code

private theorem rightOutside {base : Addr} {s : State} (e : Entry base s) :
    Disjoint base 104 (output s + 8) 8 :=
  fun a code output => e.codeSeparate a (subspan (offset := 8) (size := 8) (by decide) output) code

private theorem firstImage {base : Addr} {s : State} (e : Entry base s) :
    HasImage base (firstMemory s) := updateImage (result s).1 e.loaded (leftOutside e)

private theorem finalImage {base : Addr} {s : State} (e : Entry base s) :
    HasImage base (referenceMemory s) := updateImage (result s).2 (firstImage e) (rightOutside e)

private theorem step0 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (s) (state1 base s) (eventAt base s 0) := by
  let u := s
  have pc : u.pc = pcAt base 0 := by simpa [u, pcAt] using e.pc
  have grant : u.mem.canRead (u.readReg64 (.gpr 0) + 640#64) 8 = true := e.configReadable.1
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 1 v := advance_eval base 0 v (atSite.trans pc)
  apply observedStep (s := u) 0 e.loaded e.running pc
  · change accessGranted u (.ldr .W64 .X64 false x9 (.Offset (.gpr 0) 640))
    exact grant
  · change (program base).evalInst (.ldr .W64 .X64 false x9 (.Offset (.gpr 0) 640)) u = _
    rw [load64 base u 9 0 640 grant]
    exact nextPC _ rfl
  · change (u.pc, some (u.readReg64 (.gpr 0) + 640#64, 8, false)) = eventAt base s 0
    rw [pc]
    rfl

private theorem step1 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state1 base s) (state2 base s) (eventAt base s 1) := by
  let u := state1 base s
  have pc : u.pc = pcAt base 1 := rfl
  have grant : u.mem.canRead (u.readReg64 (.gpr 0) + 688#64) 8 = true := e.configReadable.2
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 2 v := advance_eval base 1 v (atSite.trans pc)
  apply observedStep (s := u) 1 (e.loaded) e.running pc
  · change accessGranted u (.ldr .W64 .X64 false x10 (.Offset (.gpr 0) 688))
    exact grant
  · change (program base).evalInst (.ldr .W64 .X64 false x10 (.Offset (.gpr 0) 688)) u = _
    rw [load64 base u 10 0 688 grant]
    exact nextPC _ rfl
  · change (u.pc, some (u.readReg64 (.gpr 0) + 688#64, 8, false)) = eventAt base s 1
    rw [pc]
    rfl

private theorem step2 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state2 base s) (state3 base s) (eventAt base s 2) := by
  let u := state2 base s
  have pc : u.pc = pcAt base 2 := rfl
  have grant : u.mem.canRead (u.readReg64 (.gpr 1) + 0#64) 8 = true := by simpa only [BitVec.add_zero] using e.inputReadable
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 3 v := advance_eval base 2 v (atSite.trans pc)
  apply observedStep (s := u) 2 (e.loaded) e.running pc
  · change accessGranted u (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 1) 0#64))
    exact grant
  · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 1) 0#64)) u = _
    rw [load64 base u 11 1 0#64 grant, BitVec.add_zero]
    exact nextPC _ rfl
  · change (u.pc, some (u.readReg64 (.gpr 1) + 0#64, 8, false)) = eventAt base s 2
    rw [pc]
    change (pcAt base 2, some (u.readReg64 (.gpr 1) + 0#64, 8, false)) = _
    rw [BitVec.add_zero]
    rfl

private theorem step3 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state3 base s) (state4 base s) (eventAt base s 3) := by
  let u := state3 base s
  have pc : u.pc = pcAt base 3 := rfl
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 4 v := advance_eval base 3 v (atSite.trans pc)
  apply observedStep (s := u) 3 (e.loaded) e.running pc
  · change accessGranted u (.addSubShift .W64 .ADD x9 x9 x10 .LSL 0)
    exact trivial
  · change (program base).evalInst (.addSubShift .W64 .ADD x9 x9 x10 .LSL 0) u = _
    rw [addShift base u 9 9 10 0 (by decide), BitVec.shiftLeft_zero]
    exact nextPC _ rfl
  · change (u.pc, none) = eventAt base s 3
    rw [pc]
    rfl

private theorem step4 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state4 base s) (state5 base s) (eventAt base s 4) := by
  let u := state4 base s
  have pc : u.pc = pcAt base 4 := rfl
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 5 v := advance_eval base 4 v (atSite.trans pc)
  apply observedStep (s := u) 4 (e.loaded) e.running pc
  · change accessGranted u (.addSubShift .W64 .SUBS x9 x9 x11 .LSL 0)
    exact trivial
  · change (program base).evalInst (.addSubShift .W64 .SUBS x9 x9 x11 .LSL 0) u = _
    rw [subs base u 9 9 11]
    exact nextPC _ rfl
  · change (u.pc, none) = eventAt base s 4
    rw [pc]
    rfl

private theorem step5 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state5 base s) (state6 base s) (eventAt base s 5) := by
  let u := state5 base s
  have pc : u.pc = pcAt base 5 := rfl
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 6 v := advance_eval base 5 v (atSite.trans pc)
  apply observedStep (s := u) 5 (e.loaded) e.running pc
  · change accessGranted u (.condSelect .W64 .CSEL x9 x9 .xzr .CS)
    exact trivial
  · change (program base).evalInst (.condSelect .W64 .CSEL x9 x9 .xzr .CS) u = _
    rw [selectSaturated]
    have flag : u.pstate = compareFlags (count s) (index s) := rfl
    have value : u.readReg64 x9 = count s - index s := rfl
    rw [flag, value, compare_carry]
    have choice := saturation (index := index s) e.inputs
    change (if (index s).toNat ≤ (count s).toNat then count s - index s else 0#64) =
      BitVec.ofNat 64 (row (chosen s)) at choice
    have selected : (if decide ((index s).toNat ≤ (count s).toNat) then
        count s - index s else (0 : Word)) = BitVec.ofNat 64 (row (chosen s)) := by
      by_cases h : (index s).toNat ≤ (count s).toNat <;> simpa [h] using choice
    rw [selected]
    exact nextPC _ rfl
  · change (u.pc, none) = eventAt base s 5
    rw [pc]
    rfl

private theorem step6 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state6 base s) (state7 base s) (eventAt base s 6) := by
  let u := state6 base s
  have pc : u.pc = pcAt base 6 := rfl
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 7 v := advance_eval base 6 v (atSite.trans pc)
  apply observedStep (s := u) 6 (e.loaded) e.running pc
  · change accessGranted u (.adr false x10 32)
    exact trivial
  · change (program base).evalInst (.adr false x10 32) u = _
    change (u.writeReg64 x10 (u.pc + 32#64)).advancePC = _
    rw [pc, show pcAt base 6 + 32#64 = base + 56#64 by simp [pcAt, BitVec.add_assoc]]
    exact nextPC _ rfl
  · change (u.pc, none) = eventAt base s 6
    rw [pc]
    rfl

private theorem step7 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state7 base s) (state8 base s) (eventAt base s 7) := by
  let u := state7 base s
  have pc : u.pc = pcAt base 7 := rfl
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 8 v := advance_eval base 7 v (atSite.trans pc)
  apply observedStep (s := u) 7 (e.loaded) e.running pc
  · change accessGranted u (.addSubShift .W64 .ADD x10 x10 x9 .LSL 4)
    exact trivial
  · change (program base).evalInst (.addSubShift .W64 .ADD x10 x10 x9 .LSL 4) u = _
    rw [addShift base u 10 10 9 4 (by decide)]
    have table : u.readReg64 x10 = base + 56#64 := rfl
    have rowValue : u.readReg64 x9 = BitVec.ofNat 64 (row (chosen s)) := rfl
    rw [table, rowValue, literal_address]
    exact nextPC _ rfl
  · change (u.pc, none) = eventAt base s 7
    rw [pc]
    rfl

private theorem step8 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state8 base s) (state9 base s) (eventAt base s 8) := by
  let u := state8 base s
  have pc : u.pc = pcAt base 8 := rfl
  have grant : u.mem.canRead (u.readReg64 (.gpr 10) + 0#64) 8 = true := by simpa only [BitVec.add_zero] using (e.literals (chosen s)).1
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 9 v := advance_eval base 8 v (atSite.trans pc)
  apply observedStep (s := u) 8 (e.loaded) e.running pc
  · change accessGranted u (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 10) 0#64))
    exact grant
  · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 10) 0#64)) u = _
    rw [load64 base u 11 10 0#64 grant, BitVec.add_zero]
    have table : u.readReg64 x10 = literal base (chosen s) := rfl
    rw [table, show u.mem = s.mem from rfl, (e.literals (chosen s)).2.2.1]
    exact nextPC _ rfl
  · change (u.pc, some (u.readReg64 (.gpr 10) + 0#64, 8, false)) = eventAt base s 8
    rw [pc]
    change (pcAt base 8, some (u.readReg64 (.gpr 10) + 0#64, 8, false)) = _
    rw [BitVec.add_zero]
    rfl

private theorem step9 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state9 base s) (state10 base s) (eventAt base s 9) := by
  let u := state9 base s
  have pc : u.pc = pcAt base 9 := rfl
  have grant : u.mem.canRead (u.readReg64 (.gpr 10) + 8#64) 8 = true := (e.literals (chosen s)).2.1
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 10 v := advance_eval base 9 v (atSite.trans pc)
  apply observedStep (s := u) 9 (e.loaded) e.running pc
  · change accessGranted u (.ldr .W64 .X64 false x12 (.Offset x10 8))
    exact grant
  · change (program base).evalInst (.ldr .W64 .X64 false x12 (.Offset x10 8)) u = _
    rw [load64 base u 12 10 8 grant]
    have table : u.readReg64 x10 = literal base (chosen s) := rfl
    rw [table, show u.mem = s.mem from rfl, (e.literals (chosen s)).2.2.2]
    exact nextPC _ rfl
  · change (u.pc, some (u.readReg64 (.gpr 10) + 8#64, 8, false)) = eventAt base s 9
    rw [pc]
    rfl

private theorem step10 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state10 base s) (state11 base s) (eventAt base s 10) := by
  let u := state10 base s
  have pc : u.pc = pcAt base 10 := rfl
  have grant : u.mem.canWrite (u.readReg64 (.gpr 2) + 0#64) 8 = true := by simpa only [BitVec.add_zero] using e.outputWritable.1
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 11 v := advance_eval base 10 v (atSite.trans pc)
  apply observedStep (s := u) 10 (e.loaded) e.running pc
  · change accessGranted u (.str .X64 (.gpr 11) (.Offset (.gpr 2) 0#64))
    exact grant
  · change (program base).evalInst (.str .X64 (.gpr 11) (.Offset (.gpr 2) 0#64)) u = _
    rw [store64 base u 11 2 0#64 grant, BitVec.add_zero]
    exact nextPC _ rfl
  · change (u.pc, some (u.readReg64 (.gpr 2) + 0#64, 8, true)) = eventAt base s 10
    rw [pc]
    change (pcAt base 10, some (u.readReg64 (.gpr 2) + 0#64, 8, true)) = _
    rw [BitVec.add_zero]
    rfl

private theorem step11 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state11 base s) (state12 base s) (eventAt base s 11) := by
  let u := state11 base s
  have pc : u.pc = pcAt base 11 := rfl
  have grant : u.mem.canWrite (u.readReg64 (.gpr 2) + 8#64) 8 = true := (write_canWrite _ _ _ _ _).trans e.outputWritable.2
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 12 v := advance_eval base 11 v (atSite.trans pc)
  apply observedStep (s := u) 11 (firstImage e) e.running pc
  · change accessGranted u (.str .X64 x12 (.Offset x2 8))
    exact grant
  · change (program base).evalInst (.str .X64 x12 (.Offset x2 8)) u = _
    rw [store64 base u 12 2 8 grant]
    exact nextPC _ rfl
  · change (u.pc, some (u.readReg64 (.gpr 2) + 8#64, 8, true)) = eventAt base s 11
    rw [pc]
    rfl

private theorem step12 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state12 base s) (state13 base s) (eventAt base s 12) := by
  let u := state12 base s
  have pc : u.pc = pcAt base 12 := rfl
  have nextPC (v : State) (atSite : v.pc = u.pc) :
      v.advancePC = advance base 13 v := advance_eval base 12 v (atSite.trans pc)
  apply observedStep (s := u) 12 (finalImage e) e.running pc
  · change accessGranted u (.moveWide .W64 .MOVZ .x0 0 0)
    exact trivial
  · change (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) u = _
    change (u.writeReg64 .x0 0).advancePC = _
    exact nextPC _ rfl
  · change (u.pc, none) = eventAt base s 12
    rw [pc]
    rfl

private theorem step13 {base : Addr} {s : State} (e : Entry base s) :
    ObservedStep (program base) (state13 base s) (state14 base s) (eventAt base s 13) := by
  let u := state13 base s
  have pc : u.pc = pcAt base 13 := rfl
  apply observedStep (s := u) 13 (finalImage e) e.running pc
  · change accessGranted u (.ret .lr)
    exact trivial
  · change (program base).evalInst (.ret .lr) u = _
    rfl
  · change (u.pc, none) = eventAt base s 13
    rw [pc]
    rfl

def completed (base : Addr) (s : State) : State := state14 base s

theorem serial {base : Addr} {s : State} (e : Entry base s) :
    Retires (program base) (callTrace base s) s (completed base s) := by
  unfold callTrace path
  change Retires (program base) ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].map
    (eventAt base s)) (s) (state14 base s)
  exact .next (step0 e) (.next (step1 e) (.next (step2 e) (.next (step3 e)
    (.next (step4 e) (.next (step5 e) (.next (step6 e) (.next (step7 e)
      (.next (step8 e) (.next (step9 e) (.next (step10 e) (.next (step11 e)
        (.next (step12 e) (.next (step13 e) (.done _))))))))))))))

theorem completed_memory (base : Addr) (s : State) :
    (completed base s).mem = referenceMemory s := rfl

theorem completed_status (base : Addr) (s : State) :
    (completed base s).readReg64 .x0 = 0#64 := rfl

theorem completed_return (base : Addr) (s : State) :
    (completed base s).pc = s.readReg64 .lr ∧ (completed base s).sp = s.sp ∧
      (completed base s).status = s.status := ⟨rfl, rfl, rfl⟩

theorem completed_ambient (base : Addr) (s : State) :
    ambient (completed base s) = ambient s := rfl

theorem completed_register (base : Addr) (s : State) (i : BitVec 5)
    (outside : i ∉ [0#5, 9#5, 10#5, 11#5, 12#5]) :
    (completed base s).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  simp [completed, state1, state2, state3, state4, state5, state6, state7, state8, state9, state10, state11, state12, state13, state14, advance, State.readReg64, State.writeReg64, State.setPC,
    State.setPState, State.setMem, RegFile.read, RegFile.write, x9, x10, x11, x12, outside]

end Libp2p.GsProposal.ARM64
