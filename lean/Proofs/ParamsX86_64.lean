import Proofs.ParamsX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.Params.X86_64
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

private theorem observeAt {base input table usedAddr flagsAddr scoringAddr output stack : Val} {s : Cpu} (i : Fin 14)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base input table usedAddr flagsAddr scoringAddr output stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base input table usedAddr flagsAddr scoringAddr output stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

private theorem mem_effect0 (s : Cpu) : (effect 0 s).mem = s.mem := rfl
private theorem mem_effect1 (s : Cpu) : (effect 1 s).mem = s.mem := rfl
private theorem mem_effect2 (s : Cpu) : (effect 2 s).mem = s.mem := rfl
private theorem mem_effect3 (s : Cpu) : (effect 3 s).mem = s.mem := rfl
private theorem mem_effect4 (s : Cpu) : (effect 4 s).mem = s.mem := rfl
private theorem mem_effect5 (s : Cpu) : (effect 5 s).mem = s.mem := rfl
private theorem mem_effect6 (s : Cpu) : (effect 6 s).mem = s.mem := rfl
private theorem mem_effect7 (s : Cpu) : (effect 7 s).mem = s.mem := rfl
private theorem mem_effect8 (s : Cpu) : (effect 8 s).mem = s.mem := rfl
private theorem mem_effect9 (s : Cpu) : (effect 9 s).mem = s.mem := rfl
private theorem mem_effect10 (s : Cpu) : (effect 10 s).mem = s.mem := rfl
private theorem mem_effect12 (s : Cpu) : (effect 12 s).mem = s.mem := rfl
private theorem rsp_effect0 (s : Cpu) : (effect 0 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect1 (s : Cpu) : (effect 1 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect2 (s : Cpu) : (effect 2 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect3 (s : Cpu) : (effect 3 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect4 (s : Cpu) : (effect 4 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect5 (s : Cpu) : (effect 5 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect6 (s : Cpu) : (effect 6 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect7 (s : Cpu) : (effect 7 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect8 (s : Cpu) : (effect 8 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect9 (s : Cpu) : (effect 9 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect10 (s : Cpu) : (effect 10 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect11 (s : Cpu) : (effect 11 s).regs.rsp = s.regs.rsp := rfl
private theorem rsp_effect12 (s : Cpu) : (effect 12 s).regs.rsp = s.regs.rsp := rfl

private theorem mem_effect13 (s : Cpu) : (effect 13 s).mem = s.mem := rfl
private theorem zero_effect12 (s : Cpu) : (effect 12 s).regs.rax = 0#64 := rfl
private theorem rax_effect13 (s : Cpu) : (effect 13 s).regs.rax = s.regs.rax := rfl

private theorem frames (i : Fin 14) (s : Cpu) :
    (effect i s).ms = s.ms ∧ ambient (effect i s) = ambient s ∧
    (effect i s).oracle.bits = s.oracle.bits ∧
    (∀ r : GPR, r ∉ ([.rax, .rcx, .rsi, .rsp] : List GPR) →
      (effect i s).regs.get r = s.regs.get r) := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro r keep
    cases r <;> first | rfl | simp at keep

private theorem runs_cons {base : Val} {s t final : Cpu} {n : Nat}
    (run : s.ms = none) {inst : Instr} (fetch : fetch base s = some inst)
    (h : step inst s = t) (rest : Runs base n t final) :
    Runs base (n + 1) s final :=
  Runs.step run fetch (h.symm ▸ rest)

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Runs base 14 s final ∧ Retires base (callTrace base s) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rsi, .rsp] : List GPR) → final.regs.get r = s.regs.get r) ∧
      ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits := by
  let a0 := s
  let a1 := effect 0 a0
  let a2 := effect 1 a1
  let a3 := effect 2 a2
  let a4 := effect 3 a3
  let a5 := effect 4 a4
  let a6 := effect 5 a5
  let a7 := effect 6 a6
  let a8 := effect 7 a7
  let a9 := effect 8 a8
  let a10 := effect 9 a9
  let a11 := effect 10 a10
  let a12 := effect 11 a11
  let a13 := effect 12 a12
  let a14 := effect 13 a13
  let event := eventAt base s.regs.rsi (tableField s) (usedAddress s) (flagsAddress s)
    (scoringAddress s) s.regs.rdx s.regs.rsp
  have addr : a3.regs.rsi = usedAddress s := by
    change s.regs.rdi + (indexValue s * 456#64 + tableStart s) = _
    rw [BitVec.add_comm (indexValue s * 456#64) (tableStart s)]
    rfl
  have cmp_z (a : Val) (f : Flags) : (Flags.sub .q a 0 f).zf = (a == 0) := by
    simp only [Flags.sub, Flags.subResult, Flags.fromResult, Value.trunc, Value.isZero, Value.uval, BitVec.sub_zero]
    rw [show a - (0 : Val) = a from BitVec.sub_zero a,
      show Size.q.mask = BitVec.allOnes 64 from rfl, BitVec.and_allOnes, BitVec.and_allOnes]
  have test_z (a : Val) (af : Bool) (f : Flags) : (Flags.logic .q a af f).zf = (a == 0) := by
    simp [Flags.logic, Flags.fromResult, Value.isZero, Value.uval, Size.mask]
  have usedZ : a6.flags.zf = (used s == 0) := by
    change (Flags.sub .q (s.mem.readSize .q a3.regs.rsi) 0 a5.flags).zf = _
    rw [addr]
    exact cmp_z _ _
  have flagsZ : a8.flags.zf = (flags s &&& 2 == 0) := by
    change (Flags.logic .q (s.mem.readSize .q (a3.regs.rsi + 8) &&& 2) a7.undefBit.1 a7.flags).zf = _
    rw [addr]
    exact test_z _ _ _
  have scoringZ : a10.flags.zf = (scoring s == 0) := cmp_z _ _
  have pushed : a11.regs.rax = resultOffset s := by
    change (if a10.flags.zf then 0 else if a8.flags.zf then 0 else if a6.flags.zf then 0
      else indexValue s * 456#64 + tableStart s + 320) = _
    simp only [scoringZ, flagsZ, usedZ, beq_iff_eq]
    rw [BitVec.add_comm (indexValue s * 456#64) (tableStart s)]
    exact guardSelect _ _ _ _ _
  have mem : a12.mem = referenceMemory s := by
    exact congrArg (s.mem.writeSize .q s.regs.rdx) pushed
  have loaded : ImageLoaded base a12.mem := mem.symm ▸ writeLeavesImage base s entry _
  have beforeReturnMem : a13.mem = referenceMemory s := (mem_effect12 a12).trans mem
  have sp1 : a1.regs.rsp = s.regs.rsp := (rsp_effect0 a0).trans rfl
  have sp2 : a2.regs.rsp = s.regs.rsp := (rsp_effect1 a1).trans sp1
  have sp3 : a3.regs.rsp = s.regs.rsp := (rsp_effect2 a2).trans sp2
  have sp4 : a4.regs.rsp = s.regs.rsp := (rsp_effect3 a3).trans sp3
  have sp5 : a5.regs.rsp = s.regs.rsp := (rsp_effect4 a4).trans sp4
  have sp6 : a6.regs.rsp = s.regs.rsp := (rsp_effect5 a5).trans sp5
  have sp7 : a7.regs.rsp = s.regs.rsp := (rsp_effect6 a6).trans sp6
  have sp8 : a8.regs.rsp = s.regs.rsp := (rsp_effect7 a7).trans sp7
  have sp9 : a9.regs.rsp = s.regs.rsp := (rsp_effect8 a8).trans sp8
  have sp10 : a10.regs.rsp = s.regs.rsp := (rsp_effect9 a9).trans sp9
  have sp11 : a11.regs.rsp = s.regs.rsp := (rsp_effect10 a10).trans sp10
  have sp12 : a12.regs.rsp = s.regs.rsp := (rsp_effect11 a11).trans sp11
  have sp13 : a13.regs.rsp = s.regs.rsp := (rsp_effect12 a12).trans sp12
  have ret : a13.mem.readSize .q a13.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    calc
      _ = (referenceMemory s).readSize .q s.regs.rsp :=
        (congrArg (a13.mem.readSize .q) sp13).trans
          (congrArg (fun (memory : Mem) => memory.readSize .q s.regs.rsp) beforeReturnMem)
      _ = _ := writeLeavesReturn base s entry (resultOffset s)
  have pc0 : a0.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : a1.rip = base + 7#64 := by
    change a0.rip + 7#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : a2.rip = base + 14#64 := by
    change a1.rip + 7#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : a3.rip = base + 18#64 := by
    change a2.rip + 4#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : a4.rip = base + 24#64 := by
    change a3.rip + 6#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : a5.rip = base + 26#64 := by
    change a4.rip + 2#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have pc6 : a6.rip = base + 30#64 := by
    change a5.rip + 4#64 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have pc7 : a7.rip = base + 34#64 := by
    change a6.rip + 4#64 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : a8.rip = base + 42#64 := by
    change a7.rip + 8#64 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have pc9 : a9.rip = base + 46#64 := by
    change a8.rip + 4#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have pc10 : a10.rip = base + 54#64 := by
    change a9.rip + 8#64 = _
    rw [pc9, BitVec.add_assoc]
    rfl
  have pc11 : a11.rip = base + 58#64 := by
    change a10.rip + 4#64 = _
    rw [pc10, BitVec.add_assoc]
    rfl
  have pc12 : a12.rip = base + 61#64 := by
    change a11.rip + 3#64 = _
    rw [pc11, BitVec.add_assoc]
    rfl
  have pc13 : a13.rip = base + 63#64 := by
    change a12.rip + 2#64 = _
    rw [pc12, BitVec.add_assoc]
    rfl
  have loaded0 : ImageLoaded base a0.mem := entry.loaded
  have loaded1 : ImageLoaded base a1.mem := (mem_effect0 a0).symm ▸ loaded0
  have loaded2 : ImageLoaded base a2.mem := (mem_effect1 a1).symm ▸ loaded1
  have loaded3 : ImageLoaded base a3.mem := (mem_effect2 a2).symm ▸ loaded2
  have loaded4 : ImageLoaded base a4.mem := (mem_effect3 a3).symm ▸ loaded3
  have loaded5 : ImageLoaded base a5.mem := (mem_effect4 a4).symm ▸ loaded4
  have loaded6 : ImageLoaded base a6.mem := (mem_effect5 a5).symm ▸ loaded5
  have loaded7 : ImageLoaded base a7.mem := (mem_effect6 a6).symm ▸ loaded6
  have loaded8 : ImageLoaded base a8.mem := (mem_effect7 a7).symm ▸ loaded7
  have loaded9 : ImageLoaded base a9.mem := (mem_effect8 a8).symm ▸ loaded8
  have loaded10 : ImageLoaded base a10.mem := (mem_effect9 a9).symm ▸ loaded9
  have loaded11 : ImageLoaded base a11.mem := (mem_effect10 a10).symm ▸ loaded10
  have loaded12 : ImageLoaded base a12.mem := loaded
  have loaded13 : ImageLoaded base a13.mem := (mem_effect12 a12).symm ▸ loaded12
  have f0 := fetch_site base a0 0 (by decide) loaded0 pc0
  have f1 := fetch_site base a1 1 (by decide) loaded1 pc1
  have f2 := fetch_site base a2 2 (by decide) loaded2 pc2
  have f3 := fetch_site base a3 3 (by decide) loaded3 pc3
  have f4 := fetch_site base a4 4 (by decide) loaded4 pc4
  have f5 := fetch_site base a5 5 (by decide) loaded5 pc5
  have f6 := fetch_site base a6 6 (by decide) loaded6 pc6
  have f7 := fetch_site base a7 7 (by decide) loaded7 pc7
  have f8 := fetch_site base a8 8 (by decide) loaded8 pc8
  have f9 := fetch_site base a9 9 (by decide) loaded9 pc9
  have f10 := fetch_site base a10 10 (by decide) loaded10 pc10
  have f11 := fetch_site base a11 11 (by decide) loaded11 pc11
  have f12 := fetch_site base a12 12 (by decide) loaded12 pc12
  have f13 := fetch_site base a13 13 (by decide) loaded13 pc13
  have h0 : step instructions[0]! a0 = a1 :=
    instruction_effect 0 a0 entry.running (fun bad => False.elim ((by decide : (0 : Nat) ≠ 13) bad))
  have h1 : step instructions[1]! a1 = a2 :=
    instruction_effect 1 a1 entry.running (fun bad => False.elim ((by decide : (1 : Nat) ≠ 13) bad))
  have h2 : step instructions[2]! a2 = a3 :=
    instruction_effect 2 a2 entry.running (fun bad => False.elim ((by decide : (2 : Nat) ≠ 13) bad))
  have h3 : step instructions[3]! a3 = a4 :=
    instruction_effect 3 a3 entry.running (fun bad => False.elim ((by decide : (3 : Nat) ≠ 13) bad))
  have h4 : step instructions[4]! a4 = a5 :=
    instruction_effect 4 a4 entry.running (fun bad => False.elim ((by decide : (4 : Nat) ≠ 13) bad))
  have h5 : step instructions[5]! a5 = a6 :=
    instruction_effect 5 a5 entry.running (fun bad => False.elim ((by decide : (5 : Nat) ≠ 13) bad))
  have h6 : step instructions[6]! a6 = a7 :=
    instruction_effect 6 a6 entry.running (fun bad => False.elim ((by decide : (6 : Nat) ≠ 13) bad))
  have h7 : step instructions[7]! a7 = a8 :=
    instruction_effect 7 a7 entry.running (fun bad => False.elim ((by decide : (7 : Nat) ≠ 13) bad))
  have h8 : step instructions[8]! a8 = a9 :=
    instruction_effect 8 a8 entry.running (fun bad => False.elim ((by decide : (8 : Nat) ≠ 13) bad))
  have h9 : step instructions[9]! a9 = a10 :=
    instruction_effect 9 a9 entry.running (fun bad => False.elim ((by decide : (9 : Nat) ≠ 13) bad))
  have h10 : step instructions[10]! a10 = a11 :=
    instruction_effect 10 a10 entry.running (fun bad => False.elim ((by decide : (10 : Nat) ≠ 13) bad))
  have h11 : step instructions[11]! a11 = a12 :=
    instruction_effect 11 a11 entry.running (fun bad => False.elim ((by decide : (11 : Nat) ≠ 13) bad))
  have h12 : step instructions[12]! a12 = a13 :=
    instruction_effect 12 a12 entry.running (fun bad => False.elim ((by decide : (12 : Nat) ≠ 13) bad))
  have h13 : step instructions[13]! a13 = a14 :=
    instruction_effect 13 a13 entry.running (fun _ => ret.symm ▸ entry.returnCanonical)
  have o0 : ObservedStep base a0 a1 (event 0) := by
    rw [← h0]
    apply observeAt 0 (s := a0) entry.running f0
    change (a0.rip, [(false, s.regs.rsi + 0#64 + 0#64, 8)]) = _
    rw [pc0]
    simp [eventAt, offsets]
  have o1 : ObservedStep base a1 a2 (event 1) := by
    rw [← h1]
    apply observeAt 1 (s := a1) entry.running f1
    change (a1.rip, [(false, s.regs.rdi + 0#64 + 1344#64, 8)]) = _
    rw [pc1]
    simp only [BitVec.add_zero] <;> rfl
  have o2 : ObservedStep base a2 a3 (event 2) := by
    rw [← h2]
    apply observeAt 2 (s := a2) entry.running f2
    change (a2.rip, []) = _
    rw [pc2]
    rfl
  have o3 : ObservedStep base a3 a4 (event 3) := by
    rw [← h3]
    apply observeAt 3 (s := a3) entry.running f3
    change (a3.rip, []) = _
    rw [pc3]
    rfl
  have o4 : ObservedStep base a4 a5 (event 4) := by
    rw [← h4]
    apply observeAt 4 (s := a4) entry.running f4
    change (a4.rip, []) = _
    rw [pc4]
    rfl
  have o5 : ObservedStep base a5 a6 (event 5) := by
    rw [← h5]
    apply observeAt 5 (s := a5) entry.running f5
    change (a5.rip, [(false, a3.regs.rsi + 0#64 + 0#64, 8)]) = _
    rw [pc5, addr]
    simp only [BitVec.add_zero] <;> rfl
  have o6 : ObservedStep base a6 a7 (event 6) := by
    rw [← h6]
    apply observeAt 6 (s := a6) entry.running f6
    change (a6.rip, []) = _
    rw [pc6]
    rfl
  have o7 : ObservedStep base a7 a8 (event 7) := by
    rw [← h7]
    apply observeAt 7 (s := a7) entry.running f7
    change (a7.rip, [(false, a3.regs.rsi + 0#64 + 8#64, 8)]) = _
    rw [pc7, addr]
    simp only [BitVec.add_zero] <;> rfl
  have o8 : ObservedStep base a8 a9 (event 8) := by
    rw [← h8]
    apply observeAt 8 (s := a8) entry.running f8
    change (a8.rip, []) = _
    rw [pc8]
    rfl
  have o9 : ObservedStep base a9 a10 (event 9) := by
    rw [← h9]
    apply observeAt 9 (s := a9) entry.running f9
    change (a9.rip, [(false, s.regs.rdi + 0#64 + 920#64, 8)]) = _
    rw [pc9]
    simp only [BitVec.add_zero] <;> rfl
  have o10 : ObservedStep base a10 a11 (event 10) := by
    rw [← h10]
    apply observeAt 10 (s := a10) entry.running f10
    change (a10.rip, []) = _
    rw [pc10]
    rfl
  have o11 : ObservedStep base a11 a12 (event 11) := by
    rw [← h11]
    apply observeAt 11 (s := a11) entry.running f11
    change (a11.rip, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
    rw [pc11]
    simp only [BitVec.add_zero] <;> rfl
  have o12 : ObservedStep base a12 a13 (event 12) := by
    rw [← h12]
    apply observeAt 12 (s := a12) entry.running f12
    change (a12.rip, []) = _
    rw [pc12]
    rfl
  have o13 : ObservedStep base a13 a14 (event 13) := by
    rw [← h13]
    apply observeAt 13 (s := a13) entry.running f13
    change (a13.rip, [(false, s.regs.rsp, 8)]) = _
    rw [pc13]
    rfl
  have zero : a14.regs.rax = 0#64 := (rax_effect13 a13).trans (zero_effect12 a12)
  have finalMem : a14.mem = referenceMemory s := (mem_effect13 a13).trans beforeReturnMem
  obtain ⟨live0, ambient0, bits0, keep0⟩ := frames 0 a0
  obtain ⟨live1, ambient1, bits1, keep1⟩ := frames 1 a1
  obtain ⟨live2, ambient2, bits2, keep2⟩ := frames 2 a2
  obtain ⟨live3, ambient3, bits3, keep3⟩ := frames 3 a3
  obtain ⟨live4, ambient4, bits4, keep4⟩ := frames 4 a4
  obtain ⟨live5, ambient5, bits5, keep5⟩ := frames 5 a5
  obtain ⟨live6, ambient6, bits6, keep6⟩ := frames 6 a6
  obtain ⟨live7, ambient7, bits7, keep7⟩ := frames 7 a7
  obtain ⟨live8, ambient8, bits8, keep8⟩ := frames 8 a8
  obtain ⟨live9, ambient9, bits9, keep9⟩ := frames 9 a9
  obtain ⟨live10, ambient10, bits10, keep10⟩ := frames 10 a10
  obtain ⟨live11, ambient11, bits11, keep11⟩ := frames 11 a11
  obtain ⟨live12, ambient12, bits12, keep12⟩ := frames 12 a12
  obtain ⟨live13, ambient13, bits13, keep13⟩ := frames 13 a13
  have live : a14.ms = none := live13.trans (live12.trans (live11.trans (live10.trans (live9.trans (live8.trans (live7.trans (live6.trans (live5.trans (live4.trans (live3.trans (live2.trans (live1.trans (live0.trans (entry.running))))))))))))))
  have preserved : ambient a14 = ambient s := ambient13.trans (ambient12.trans (ambient11.trans (ambient10.trans (ambient9.trans (ambient8.trans (ambient7.trans (ambient6.trans (ambient5.trans (ambient4.trans (ambient3.trans (ambient2.trans (ambient1.trans (ambient0)))))))))))))
  have bits : a14.oracle.bits = s.oracle.bits := bits13.trans (bits12.trans (bits11.trans (bits10.trans (bits9.trans (bits8.trans (bits7.trans (bits6.trans (bits5.trans (bits4.trans (bits3.trans (bits2.trans (bits1.trans (bits0)))))))))))))
  refine ⟨a14, ?_, .next o0 <| .next o1 <| .next o2 <| .next o3 <| .next o4 <| .next o5 <| .next o6 <| .next o7 <| .next o8 <| .next o9 <| .next o10 <| .next o11 <| .next o12 <| .next o13 <| .done _,
    zero, ret, congrArg (· + 8#64) sp13, live, finalMem, ?_, preserved, bits⟩
  · exact runs_cons entry.running f0 h0 <| runs_cons entry.running f1 h1 <| runs_cons entry.running f2 h2 <| runs_cons entry.running f3 h3 <| runs_cons entry.running f4 h4 <| runs_cons entry.running f5 h5 <| runs_cons entry.running f6 h6 <| runs_cons entry.running f7 h7 <| runs_cons entry.running f8 h8 <| runs_cons entry.running f9 h9 <| runs_cons entry.running f10 h10 <| runs_cons entry.running f11 h11 <| runs_cons entry.running f12 h12 <| runs_cons entry.running f13 h13 <| .refl _
  · intro r keep
    exact (keep13 r keep).trans ((keep12 r keep).trans ((keep11 r keep).trans ((keep10 r keep).trans ((keep9 r keep).trans ((keep8 r keep).trans ((keep7 r keep).trans ((keep6 r keep).trans ((keep5 r keep).trans ((keep4 r keep).trans ((keep3 r keep).trans ((keep2 r keep).trans ((keep1 r keep).trans ((keep0 r keep))))))))))))))

end Libp2p.Params.X86_64
