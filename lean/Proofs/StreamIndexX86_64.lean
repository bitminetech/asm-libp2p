import Proofs.StreamIndexX86_64Steps
import Proofs.StreamIndexReference
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.StreamIndex.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)

private theorem writeLeavesImage (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rdx v) := by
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
    (s.mem.writeSize .q s.regs.rdx v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.outputSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem observeAt {base input table output stack : Val} {s : Cpu} (i : Fin 9)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base input table output stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base input table output stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

private structure ArithmeticFrame (s t : Cpu) : Prop where
  mem : t.mem = s.mem
  running : t.ms = s.ms
  stack : t.regs.rsp = s.regs.rsp
  output : t.regs.rdx = s.regs.rdx
  regs : ∀ r : GPR, r ∉ ([.rax, .rcx] : List GPR) → t.regs.get r = s.regs.get r
  env : ambient t = ambient s
  oracle : t.oracle.bits = s.oracle.bits

private theorem ArithmeticFrame.trans {s t u : Cpu} (a : ArithmeticFrame s t)
    (b : ArithmeticFrame t u) : ArithmeticFrame s u :=
  ⟨b.mem.trans a.mem, b.running.trans a.running, b.stack.trans a.stack,
   b.output.trans a.output, fun r keep => (b.regs r keep).trans (a.regs r keep),
   b.env.trans a.env, b.oracle.trans a.oracle⟩

private theorem frame2 (s : Cpu) : ArithmeticFrame s (effect 2 s) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro r keep
  cases r <;> first | rfl | simp at keep

private theorem pc2_next (s : Cpu) : (effect 2 s).rip = s.rip + 10#64 := rfl

private theorem frame3 (s : Cpu) : ArithmeticFrame s (effect 3 s) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro r keep
  cases r <;> first | rfl | simp at keep

private theorem pc3_next (s : Cpu) : (effect 3 s).rip = s.rip + 4#64 := rfl

private theorem frame4 (s : Cpu) : ArithmeticFrame s (effect 4 s) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro r keep
  cases r <;> first | rfl | simp at keep

private theorem pc4_next (s : Cpu) : (effect 4 s).rip = s.rip + 4#64 := rfl

private theorem frame5 (s : Cpu) : ArithmeticFrame s (effect 5 s) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro r keep
  cases r <;> first | rfl | simp at keep

private theorem pc5_next (s : Cpu) : (effect 5 s).rip = s.rip + 2#64 := rfl

private theorem materialized (s : Cpu) : (effect 2 s).regs.rax = s.regs.rax ∧
    (effect 2 s).regs.rcx = 0x1d37a6f4e#64 :=
  ⟨rfl, rfl⟩

private theorem multipliedReg (s : Cpu) :
    (effect 3 s).regs.rax = s.regs.rax * s.regs.rcx := rfl

private theorem shiftedReg (s : Cpu) :
    (effect 4 s).regs.rax = s.regs.rax >>> (5 : Nat) := rfl

private theorem truncatedReg (s : Cpu) :
    (effect 5 s).regs.rax = Slot.low32 s.regs.rax := by
  change (s.setReg .d .rax (Value.trunc .d s.regs.rax)).regs.get .rax = _
  rw [Slot.X86_64.writtenDouble, Slot.X86_64.trunc_double]
  unfold Slot.low32
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

private theorem extractIndex (word : Val) :
    Slot.low32 (word >>> 5) = (word.extractLsb' 5 32).setWidth 64 := by
  change ((word >>> 5).setWidth 32).setWidth 64 = _
  congr 1

section
attribute [local irreducible] effect

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem arithmeticPrefix (base : Val) (s : Cpu) (delta : Val)
    (entryPC : s.rip = base + 10#64) (ready : s.ms = none)
    (loaded : ImageLoaded base s.mem) (deltaValue : s.regs.rax = delta) :
    ∃ mid, ArithmeticFrame s mid ∧ mid.rip = base + 30#64 ∧
      mid.regs.rax = ((delta * 0x1d37a6f4e#64).extractLsb' 5 32).setWidth 64 ∧
      (∀ n final, Runs base n mid final → Runs base (n + 4) s final) ∧
      (∀ input table output stack tail final, Retires base tail mid final →
        Retires base (([2, 3, 4, 5].map (eventAt base input table output stack)) ++ tail) s final) := by
  let s3 := effect 2 s
  let s4 := effect 3 s3
  let s5 := effect 4 s4
  let s6 := effect 5 s5
  have a := frame2 s
  have b := a.trans (frame3 s3)
  have c := b.trans (frame4 s4)
  have frame := c.trans (frame5 s5)
  have pushed : s6.regs.rax = ((delta * 0x1d37a6f4e#64).extractLsb' 5 32).setWidth 64 := by
    rw [truncatedReg s5, shiftedReg s4, multipliedReg s3,
      (materialized s).1, (materialized s).2, deltaValue, extractIndex]
  have pc2 := entryPC
  have pc3 : s3.rip = base + 20#64 := by
    rw [pc2_next s, pc2, BitVec.add_assoc]
    rfl
  have pc4 : s4.rip = base + 24#64 := by
    rw [pc3_next s3, pc3, BitVec.add_assoc]
    rfl
  have pc5 : s5.rip = base + 28#64 := by
    rw [pc4_next s4, pc4, BitVec.add_assoc]
    rfl
  have pc6 : s6.rip = base + 30#64 := by
    rw [pc5_next s5, pc5, BitVec.add_assoc]
    rfl
  have ready2 : s.ms = none := ready
  have f2 := fetch_site base s 2 (by decide) loaded pc2
  have h2 : step instructions[2]! s = s3 :=
    instruction_effect 2 s ready2 (fun bad => False.elim ((by decide : (2 : Nat) ≠ 8) bad))
  have ready3 : s3.ms = none := (a.running.trans ready)
  have f3 := fetch_site base s3 3 (by decide) (show ImageLoaded base s3.mem from a.mem.symm ▸ loaded) pc3
  have h3 : step instructions[3]! s3 = s4 :=
    instruction_effect 3 s3 ready3 (fun bad => False.elim ((by decide : (3 : Nat) ≠ 8) bad))
  have ready4 : s4.ms = none := (b.running.trans ready)
  have f4 := fetch_site base s4 4 (by decide) (show ImageLoaded base s4.mem from b.mem.symm ▸ loaded) pc4
  have h4 : step instructions[4]! s4 = s5 :=
    instruction_effect 4 s4 ready4 (fun bad => False.elim ((by decide : (4 : Nat) ≠ 8) bad))
  have ready5 : s5.ms = none := (c.running.trans ready)
  have f5 := fetch_site base s5 5 (by decide) (show ImageLoaded base s5.mem from c.mem.symm ▸ loaded) pc5
  have h5 : step instructions[5]! s5 = s6 :=
    instruction_effect 5 s5 ready5 (fun bad => False.elim ((by decide : (5 : Nat) ≠ 8) bad))
  refine ⟨s6, frame, pc6, pushed, ?_, ?_⟩
  · intro n final rest
    apply Runs.step (s := s) ready2 f2
    rw [h2]
    apply Runs.step (s := s3) ready3 f3
    rw [h3]
    apply Runs.step (s := s4) ready4 f4
    rw [h4]
    apply Runs.step (s := s5) ready5 f5
    rw [h5]
    exact rest
  · intro input table output stack tail final rest
    let event := eventAt base input table output stack
    have o2 : ObservedStep base s s3 (event 2) := by
      rw [← h2]
      apply observeAt 2 (s := s) ready2 f2
      change (s.rip, []) = _
      rw [pc2]
      rfl
    have o3 : ObservedStep base s3 s4 (event 3) := by
      rw [← h3]
      apply observeAt 3 (s := s3) ready3 f3
      change (s3.rip, []) = _
      rw [pc3]
      rfl
    have o4 : ObservedStep base s4 s5 (event 4) := by
      rw [← h4]
      apply observeAt 4 (s := s4) ready4 f4
      change (s4.rip, []) = _
      rw [pc4]
      rfl
    have o5 : ObservedStep base s5 s6 (event 5) := by
      rw [← h5]
      apply observeAt 5 (s := s5) ready5 f5
      change (s5.rip, []) = _
      rw [pc5]
      rfl
    exact .next o2 (.next o3 (.next o4 (.next o5 rest)))

end

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Runs base 9 s final ∧ Retires base (callTrace base s) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rsp] : List GPR) → final.regs.get r = s.regs.get r) ∧
      ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits := by
  let s1 := effect 0 s
  let s2 := effect 1 s1
  have pc0 : s.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : s1.rip = base + 3#64 := by
    change s.rip + 3#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : s2.rip = base + 10#64 := by
    change s1.rip + 7#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have loaded2 : ImageLoaded base s2.mem := entry.loaded
  have delta : s2.regs.rax = inputOffset s - tableStart s := rfl
  obtain ⟨s6, frame, pc6, index, cpu, observed⟩ :=
    arithmeticPrefix base s2 (inputOffset s - tableStart s) pc2 entry.running loaded2 delta
  let s7 := effect 6 s6
  let s8 := effect 7 s7
  let final := effect 8 s8
  let event := eventAt base s.regs.rsi (tableField s) s.regs.rdx s.regs.rsp
  have running : s6.ms = none := frame.running.trans entry.running
  have stack : s6.regs.rsp = s.regs.rsp := frame.stack
  have out : s6.regs.rdx = s.regs.rdx := frame.output
  have same : s6.mem = s.mem := frame.mem
  have pushed : s6.regs.rax = resultIndex s := index.trans (machineIndex _ _ entry.layout entry.offsetValid)
  have mem : s7.mem = referenceMemory s := by
    change s6.mem.writeSize .q s6.regs.rdx s6.regs.rax = _
    rw [pushed, same, out]
    rfl
  have loaded6 : ImageLoaded base s6.mem := by rw [same]; exact entry.loaded
  have loaded : ImageLoaded base s7.mem := by rw [mem]; exact writeLeavesImage base s entry _
  have ret : s8.mem.readSize .q s8.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change s7.mem.readSize .q s6.regs.rsp = _
    rw [mem, stack]
    exact writeLeavesReturn base s entry _
  have pc7 : s7.rip = base + 33#64 := by
    change s6.rip + 3#64 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : s8.rip = base + 35#64 := by
    change s7.rip + 2#64 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have f0 := fetch_site base s 0 (by decide) entry.loaded pc0
  have h0 : step instructions[0]! s = s1 :=
    instruction_effect 0 s entry.running (fun bad => False.elim ((by decide : (0 : Nat) ≠ 8) bad))
  have f1 := fetch_site base s1 1 (by decide) entry.loaded pc1
  have h1 : step instructions[1]! s1 = s2 :=
    instruction_effect 1 s1 entry.running (fun bad => False.elim ((by decide : (1 : Nat) ≠ 8) bad))
  have f6 := fetch_site base s6 6 (by decide) loaded6 pc6
  have h6 : step instructions[6]! s6 = s7 :=
    instruction_effect 6 s6 running (fun bad => False.elim ((by decide : (6 : Nat) ≠ 8) bad))
  have f7 := fetch_site base s7 7 (by decide) loaded pc7
  have h7 : step instructions[7]! s7 = s8 :=
    instruction_effect 7 s7 running (fun bad => False.elim ((by decide : (7 : Nat) ≠ 8) bad))
  have f8 := fetch_site base s8 8 (by decide) loaded pc8
  have h8 : step instructions[8]! s8 = final :=
    instruction_effect 8 s8 running (fun _ => ret.symm ▸ entry.returnCanonical)
  have o0 : ObservedStep base s s1 (event 0) := by
    rw [← h0]
    apply observeAt 0 (s := s) entry.running f0
    change (s.rip, [(false, s.regs.rsi + 0#64 + 0#64, 8)]) = _
    simp [pc0, eventAt, offsets]
  have o1 : ObservedStep base s1 s2 (event 1) := by
    rw [← h1]
    apply observeAt 1 (s := s1) entry.running f1
    change (s1.rip, [(false, s.regs.rdi + 0#64 + 1312#64, 8)]) = _
    rw [pc1, BitVec.add_zero]
    rfl
  have o6 : ObservedStep base s6 s7 (event 6) := by
    rw [← h6]
    apply observeAt 6 (s := s6) running f6
    change (s6.rip, [(true, s6.regs.rdx + 0#64 + 0#64, 8)]) = _
    rw [pc6, out, BitVec.add_zero, BitVec.add_zero]
    rfl
  have o7 : ObservedStep base s7 s8 (event 7) := by
    rw [← h7]
    apply observeAt 7 (s := s7) running f7
    change (s7.rip, []) = _
    rw [pc7]
    rfl
  have o8 : ObservedStep base s8 final (event 8) := by
    rw [← h8]
    apply observeAt 8 (s := s8) running f8
    change (s8.rip, [(false, s6.regs.rsp, 8)]) = _
    rw [pc8, stack]
    rfl
  have pathTail : Retires base [event 6, event 7, event 8] s6 final :=
    .next o6 (.next o7 (.next o8 (.done _)))
  have trace := observed s.regs.rsi (tableField s) s.regs.rdx s.regs.rsp _ _ pathTail
  refine ⟨final, ?_, .next o0 (.next o1 trace), rfl, ret, ?_, running, mem, ?_, ?_, ?_⟩
  · apply Runs.step (s := s) entry.running f0
    rw [h0]
    apply Runs.step (s := s1) entry.running f1
    rw [h1]
    apply cpu 3
    apply Runs.step (s := s6) running f6
    rw [h6]
    apply Runs.step (s := s7) running f7
    rw [h7]
    apply Runs.step (s := s8) running f8
    rw [h8]
    exact .refl _
  · change s6.regs.rsp + 8 = _
    rw [stack]
  · intro r keep
    have mid := frame.regs r (by
      intro hit
      apply keep
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit ⊢
      rcases hit with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
    have untouched : final.regs.get r = s6.regs.get r := by
      cases r <;> first | rfl | simp at keep
    have initial : s2.regs.get r = s.regs.get r := by
      cases r <;> first | rfl | simp at keep
    exact untouched.trans (mid.trans initial)
  · exact frame.env
  · exact frame.oracle

end Libp2p.StreamIndex.X86_64
