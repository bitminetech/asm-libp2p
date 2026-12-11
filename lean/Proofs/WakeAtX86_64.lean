import Requirements.WakeAtX86_64
import Proofs.WakeAtReference
import Proofs.ShellSizeX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.WakeAt.X86_64
open X86
open Libp2p.ShellSize.X86_64
  (mov_load mov_store return_step zero_reg32 conditional_branch checked_branch condition_below)
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)

def compared (s : Cpu) : Cpu :=
  (s.setFlags (Flags.sub .q s.regs.rcx (current s) s.flags)).setRip (s.rip + 3)

set_option linter.unusedSimpArgs false in
theorem compareWord (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = compared s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, Regs.get, compared, current]

theorem conditionAboveEq (f : Flags) (a b : Val) :
    Cc.eval .ae (Flags.sub .q a b f) = !decide (a < b) := by
  simpa only [BitVec.lt_def] using congrArg Bool.not (condition_below f a b)

def replay (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: more => replay (step instructions[i]! s) more

def finalState (s : Cpu) : Cpu := replay s (path s)

private theorem writeLeavesImage (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rdi v) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.codeSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem writeLeavesReturn (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    (s.mem.writeSize .q s.regs.rdi v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.outputSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem observeAt {base input output stack : Val} {s : Cpu} (i : Fin 6)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base input output stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base input output stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
theorem refinement (base : Val) (s : Cpu) (entry : Entry base s) :
    let final := finalState s
    Runs base (path s).length s final ∧ Retires base (callTrace base s) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rsp] : List GPR) → final.regs.get r = s.regs.get r) ∧
      ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits := by
  let w := proposed s
  let a := (s.setReg .q .rcx w).setRip (s.rip + 3)
  let b := compared a
  have h0 : step instructions[0]! s = a := by
    simpa [a, w, proposed, Regs.get] using mov_load s .rcx .rsi 0 3 entry.running
  have h1 : step instructions[1]! a = b := compareWord a entry.running
  have aPC : a.rip = base + 3 := congrArg (· + 3) entry.pc
  have bPC : b.rip = base + 6 := by
    change a.rip + 3 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have branch : step instructions[2]! b =
      if w < current s then b.setRip (base + 8) else b.setRip (base + 11) := by
    change step ⟨.jcc .ae 3, 2⟩ b = _
    rw [conditional_branch b .ae 3 2 entry.running,
      show b.flags = Flags.sub .q w (current s) a.flags from rfl, conditionAboveEq, bPC]
    have nextPC : base + 6 + BitVec.ofNat 64 2 = base + 8 := by
      rw [BitVec.add_assoc]
      rfl
    have skipPC : base + 8 + 3 = base + 11 := by
      rw [BitVec.add_assoc]
      rfl
    rw [nextPC, skipPC]
    by_cases early : w < current s
    · rw [decide_eq_true early, if_pos early]
      rfl
    · rw [decide_eq_false early, if_neg early]
      simp only [Bool.not_false, if_true]
      exact checked_branch b (base + 11) entry.skipCanonical
  have fa := fetch_site base s 0 (by decide) entry.loaded (by simpa [offsets] using entry.pc)
  have fb := fetch_site base a 1 (by decide) entry.loaded aPC
  have fc := fetch_site base b 2 (by decide) entry.loaded bPC
  let event := eventAt base s.regs.rsi s.regs.rdi s.regs.rsp
  have oa : ObservedStep base s (step instructions[0]! s) (event 0) := by
    apply observeAt 0 (s := s) entry.running fa
    change observation s instructions[0]! = event 0
    change (s.rip, [(false, s.regs.rsi + 0#64 + 0#64, 8)]) = _
    simp only [BitVec.add_zero]
    rw [entry.pc]
    simp [event, eventAt, offsets]
  have ob : ObservedStep base a (step instructions[1]! a) (event 1) := by
    apply observeAt 1 (s := a) entry.running fb
    change observation a instructions[1]! = event 1
    change (a.rip, [(false, a.regs.rdi + 0#64 + 0#64, 8)]) = _
    simp only [BitVec.add_zero]
    rw [aPC]
    rfl
  have oc : ObservedStep base b (step instructions[2]! b) (event 2) := by
    apply observeAt 2 (s := b) entry.running fc
    change (b.rip, []) = _
    rw [bPC]
    rfl
  let beforeZero :=
    if w < current s then ({b with mem := referenceMemory s}).setRip (base + 11)
    else b.setRip (base + 11)
  have beforePC : beforeZero.rip = base + 11 := by
    unfold beforeZero
    split <;> rfl
  have beforeMem : beforeZero.mem = referenceMemory s := by
    unfold beforeZero
    split
    · rfl
    · rename_i late
      have notEarlier : ¬ proposed s < current s := late
      rw [referenceMemory, if_neg notEarlier]
      rfl
  have beforeLive : beforeZero.ms = none := by
    unfold beforeZero
    split <;> exact entry.running
  have beforeStack : beforeZero.regs.rsp = s.regs.rsp := by
    unfold beforeZero
    split <;> rfl
  let afterZero := ((beforeZero.undefBit.2.setFlags
    (Flags.logic .d 0 beforeZero.undefBit.1 beforeZero.flags)).setReg .d .rax 0).setRip
      (beforeZero.rip + 2)
  have zero : step instructions[4]! beforeZero = afterZero := zero_reg32 beforeZero .rax 2 beforeLive
  have afterPC : afterZero.rip = base + 13 := by
    change beforeZero.rip + 2 = _
    rw [beforePC, BitVec.add_assoc]
    rfl
  have afterLive : afterZero.ms = none := beforeLive
  have afterMem : afterZero.mem = referenceMemory s := beforeMem
  have afterStack : afterZero.regs.rsp = s.regs.rsp := beforeStack
  have readRet : afterZero.mem.readSize .q afterZero.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [afterMem, afterStack]
    unfold referenceMemory
    split
    · exact writeLeavesReturn base s entry _
    · rfl
  have done : step instructions[5]! afterZero =
      (afterZero.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp) := by
    have can : canonical (afterZero.mem.readSize .q afterZero.regs.rsp) = true := by
      rw [readRet]
      exact entry.returnCanonical
    have effect := return_step afterZero afterLive can
    change step instructions[5]! afterZero =
      (afterZero.setReg .q .rsp (afterZero.regs.rsp + 8)).setRip
        (afterZero.mem.readSize .q afterZero.regs.rsp) at effect
    rw [readRet, afterStack] at effect
    exact effect
  have loaded : ImageLoaded base (referenceMemory s) := by
    unfold referenceMemory
    split
    · exact writeLeavesImage base s entry _
    · exact entry.loaded
  have beforeImage : ImageLoaded base beforeZero.mem := by rw [beforeMem]; exact loaded
  have afterImage : ImageLoaded base afterZero.mem := by rw [afterMem]; exact loaded
  have fz := fetch_site base beforeZero 4 (by decide) beforeImage beforePC
  have fr := fetch_site base afterZero 5 (by decide) afterImage afterPC
  have oz : ObservedStep base beforeZero (step instructions[4]! beforeZero) (event 4) := by
    apply observeAt 4 beforeLive fz
    change (beforeZero.rip, []) = _
    rw [beforePC]
    rfl
  have oret : ObservedStep base afterZero (step instructions[5]! afterZero) (event 5) := by
    apply observeAt 5 afterLive fr
    change (afterZero.rip, [(false, afterZero.regs.rsp, 8)]) = _
    rw [afterPC, afterStack]
    rfl
  rw [h0] at oa
  rw [h1] at ob
  rw [zero] at oz
  have afterFinally :
      (step instructions[5]! afterZero).regs.rax = 0 ∧
      (step instructions[5]! afterZero).rip = s.mem.readSize .q s.regs.rsp ∧
      (step instructions[5]! afterZero).regs.rsp = s.regs.rsp + 8 ∧
      (step instructions[5]! afterZero).ms = none ∧
      (step instructions[5]! afterZero).mem = referenceMemory s ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rsp] : List GPR) →
        (step instructions[5]! afterZero).regs.get r = s.regs.get r) ∧
      ambient (step instructions[5]! afterZero) = ambient s ∧
      (step instructions[5]! afterZero).oracle.bits = s.oracle.bits := by
    rw [done]
    refine ⟨?_, rfl, rfl, afterLive, afterMem, ?_, ?_, ?_⟩
    · change afterZero.regs.rax = 0
      rfl
    · intro r keep
      dsimp only [afterZero, beforeZero]
      split <;> cases r <;> first | rfl | simp at keep
    · dsimp only [afterZero, beforeZero]
      split <;> rfl
    · dsimp only [afterZero, beforeZero]
      split <;> rfl
  by_cases early : proposed s < current s
  · let c := b.setRip (base + 8)
    have branchEffect : step instructions[2]! b = c := by simpa [w, early, c] using branch
    have fd := fetch_site base c 3 (by decide) entry.loaded rfl
    have write : step instructions[3]! c = beforeZero := by
      have mov := mov_store c .rcx .rdi 0 3 entry.running
      have data : c.regs.get .rcx = proposed s := rfl
      have dest : c.regs.get .rdi = s.regs.rdi := rfl
      have oldMem : c.mem = s.mem := rfl
      have offset : c.rip + BitVec.ofNat 64 3 = base + 11 := by
        change base + 8 + 3 = _
        rw [BitVec.add_assoc]
        rfl
      have updated : referenceMemory s = s.mem.writeSize .q s.regs.rdi (proposed s) := by
        simp [referenceMemory, early, deadline_eq]
      simp only [beforeZero, if_pos (show w < current s from early), updated]
      calc
        _ = ({ c with mem := c.mem.writeSize .q (c.regs.get .rdi + 0) (c.regs.get .rcx) }).setRip
            (c.rip + BitVec.ofNat 64 3) := mov
        _ = _ := by
          rw [data, dest, oldMem, offset, show s.regs.rdi + 0 = s.regs.rdi from BitVec.add_zero _]
          rfl
    have od : ObservedStep base c (step instructions[3]! c) (event 3) := by
      apply observeAt 3 (s := c) entry.running fd
      change observation c instructions[3]! = event 3
      change (c.rip, [(true, c.regs.rdi + 0#64 + 0#64, 8)]) = _
      simp only [BitVec.add_zero]
      rfl
    rw [branchEffect] at oc
    rw [write] at od
    simp only [finalState, callTrace, path, if_pos early, replay, h0, h1, branchEffect, write, zero]
    refine ⟨?_, ?_, afterFinally⟩
    · refine .step entry.running fa ?_
      rw [h0]
      refine .step entry.running fb ?_
      rw [h1]
      refine .step entry.running fc ?_
      rw [branchEffect]
      refine .step entry.running fd ?_
      rw [write]
      refine .step beforeLive fz ?_
      rw [zero]
      exact .step afterLive fr (.refl _)
    · exact .next oa <| .next ob <| .next oc <| .next od <| .next oz <| .next oret <| .done _
  · have branchEffect : step instructions[2]! b = beforeZero := by
      simpa [w, early, beforeZero] using branch
    rw [branchEffect] at oc
    simp only [finalState, callTrace, path, if_neg early, replay, h0, h1, branchEffect, zero]
    refine ⟨?_, ?_, afterFinally⟩
    · refine .step entry.running fa ?_
      rw [h0]
      refine .step entry.running fb ?_
      rw [h1]
      refine .step entry.running fc ?_
      rw [branchEffect]
      refine .step beforeLive fz ?_
      rw [zero]
      exact .step afterLive fr (.refl _)
    · exact .next oa <| .next ob <| .next oc <| .next oz <| .next oret <| .done _

end Libp2p.WakeAt.X86_64
