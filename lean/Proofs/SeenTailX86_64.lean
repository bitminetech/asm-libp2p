import Proofs.SeenTailX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.SeenTail.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)

private theorem writeLeavesImage (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rsi v) := by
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
    (s.mem.writeSize .q s.regs.rsi v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.outputSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem observeAt {base state output stack : Val} {s : Cpu} (i : Fin 16)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base state output stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base state output stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

private theorem observedAt {base state output stack : Val} {s t : Cpu} (i : Fin 16)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (executed : step instructions[i.val]! s = t)
    (event : observation s instructions[i.val]! = eventAt base state output stack i.val) :
    ObservedStep base s t (eventAt base state output stack i.val) :=
  executed ▸ observeAt i running fetched event

private theorem runNext {base : Val} {s t final : Cpu} {i : Instr} {n : Nat}
    (running : s.ms = none) (fetched : fetch base s = some i)
    (executed : step i s = t) (tail : Runs base n t final) : Runs base (n + 1) s final :=
  .step running fetched (executed.symm ▸ tail)

private theorem effect_keeps (s : Cpu) (i : Fin 16) (r : GPR)
    (keep : r ∉ ([.rax, .rcx, .rdx, .r8, .rsp] : List GPR)) :
    (effect i s).regs.get r = s.regs.get r := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases r <;> try solve | simp at keep
    all_goals rfl

private theorem effect_frame (s : Cpu) (i : Fin 16) :
    ambient (effect i s) = ambient s ∧ (effect i s).oracle.bits = s.oracle.bits := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem effect_mem (s : Cpu) (i : Fin 16) (noStore : i.val ≠ 13) :
    (effect i s).mem = s.mem := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact False.elim (noStore rfl) | rfl

private theorem effect_running (s : Cpu) (i : Fin 16) : (effect i s).ms = s.ms := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem image_kept (base : Val) (s : Cpu) (i : Fin 16)
    (noStore : i.val ≠ 13) (loaded : ImageLoaded base s.mem) : ImageLoaded base (effect i s).mem := by
  rw [effect_mem s i noStore]
  exact loaded

private theorem effect_keeps_stack (s : Cpu) (i : Fin 16) (noReturn : i.val ≠ 15) :
    (effect i s).regs.rsp = s.regs.rsp := by
  obtain ⟨i, bound⟩ := i
  change i ≠ 15 at noReturn
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Runs base 16 s final ∧ Retires base (callTrace base s) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rdx, .r8, .rsp] : List GPR) → final.regs.get r = s.regs.get r) ∧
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
  let a15 := effect 14 a14
  let a16 := effect 15 a15
  let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
  have image0 : ImageLoaded base a0.mem := entry.loaded
  have image1 : ImageLoaded base a1.mem := image_kept base a0 0 (by decide) image0
  have image2 : ImageLoaded base a2.mem := image_kept base a1 1 (by decide) image1
  have image3 : ImageLoaded base a3.mem := image_kept base a2 2 (by decide) image2
  have image4 : ImageLoaded base a4.mem := image_kept base a3 3 (by decide) image3
  have image5 : ImageLoaded base a5.mem := image_kept base a4 4 (by decide) image4
  have image6 : ImageLoaded base a6.mem := image_kept base a5 5 (by decide) image5
  have image7 : ImageLoaded base a7.mem := image_kept base a6 6 (by decide) image6
  have image8 : ImageLoaded base a8.mem := image_kept base a7 7 (by decide) image7
  have image9 : ImageLoaded base a9.mem := image_kept base a8 8 (by decide) image8
  have image10 : ImageLoaded base a10.mem := image_kept base a9 9 (by decide) image9
  have image11 : ImageLoaded base a11.mem := image_kept base a10 10 (by decide) image10
  have image12 : ImageLoaded base a12.mem := image_kept base a11 11 (by decide) image11
  have image13 : ImageLoaded base a13.mem := image_kept base a12 12 (by decide) image12
  have running0 : a0.ms = none := entry.running
  have running1 : a1.ms = none := (effect_running a0 0).trans running0
  have running2 : a2.ms = none := (effect_running a1 1).trans running1
  have running3 : a3.ms = none := (effect_running a2 2).trans running2
  have running4 : a4.ms = none := (effect_running a3 3).trans running3
  have running5 : a5.ms = none := (effect_running a4 4).trans running4
  have running6 : a6.ms = none := (effect_running a5 5).trans running5
  have running7 : a7.ms = none := (effect_running a6 6).trans running6
  have running8 : a8.ms = none := (effect_running a7 7).trans running7
  have running9 : a9.ms = none := (effect_running a8 8).trans running8
  have running10 : a10.ms = none := (effect_running a9 9).trans running9
  have running11 : a11.ms = none := (effect_running a10 10).trans running10
  have running12 : a12.ms = none := (effect_running a11 11).trans running11
  have running13 : a13.ms = none := (effect_running a12 12).trans running12
  have running14 : a14.ms = none := (effect_running a13 13).trans running13
  have running15 : a15.ms = none := (effect_running a14 14).trans running14
  have running16 : a16.ms = none := (effect_running a15 15).trans running15
  have pushed : a13.regs.rdx = resultOffset s := by
    change scalarOffset (entriesWord s) (countWord s) (headWord s) (usedWord s) = _
    exact scalarOffset_eq _ _ _ _ entry.layout.table.countBound entry.layout.headBound entry.layout.usedBound
  have mem : a14.mem = referenceMemory s := by
    change s.mem.writeSize .q s.regs.rsi a13.regs.rdx = _
    rw [pushed]
    rfl
  have loaded : ImageLoaded base a14.mem := by rw [mem]; exact writeLeavesImage base s entry _
  have image15 : ImageLoaded base a15.mem := image_kept base a14 14 (by decide) loaded
  have ret : a15.mem.readSize .q a15.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change a14.mem.readSize .q s.regs.rsp = _
    rw [mem]
    exact writeLeavesReturn base s entry _
  have pc0 : a0.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : a1.rip = base + 7#64 := by
    change a0.rip + 7#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : a2.rip = base + 14#64 := by
    change a1.rip + 7#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : a3.rip = base + 21#64 := by
    change a2.rip + 7#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : a4.rip = base + 24#64 := by
    change a3.rip + 3#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : a5.rip = base + 27#64 := by
    change a4.rip + 3#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have pc6 : a6.rip = base + 31#64 := by
    change a5.rip + 4#64 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have pc7 : a7.rip = base + 34#64 := by
    change a6.rip + 3#64 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : a8.rip = base + 37#64 := by
    change a7.rip + 3#64 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have pc9 : a9.rip = base + 41#64 := by
    change a8.rip + 4#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have pc10 : a10.rip = base + 48#64 := by
    change a9.rip + 7#64 = _
    rw [pc9, BitVec.add_assoc]
    rfl
  have pc11 : a11.rip = base + 51#64 := by
    change a10.rip + 3#64 = _
    rw [pc10, BitVec.add_assoc]
    rfl
  have pc12 : a12.rip = base + 55#64 := by
    change a11.rip + 4#64 = _
    rw [pc11, BitVec.add_assoc]
    rfl
  have pc13 : a13.rip = base + 58#64 := by
    change a12.rip + 3#64 = _
    rw [pc12, BitVec.add_assoc]
    rfl
  have pc14 : a14.rip = base + 61#64 := by
    change a13.rip + 3#64 = _
    rw [pc13, BitVec.add_assoc]
    rfl
  have pc15 : a15.rip = base + 63#64 := by
    change a14.rip + 2#64 = _
    rw [pc14, BitVec.add_assoc]
    rfl
  have f0 := fetch_site base a0 0 (by decide) image0 pc0
  have h0 : step instructions[0]! a0 = a1 :=
    instruction_effect 0 a0 running0 (fun bad => False.elim ((by decide : (0 : Nat) ≠ 15) bad))
  have o0 : ObservedStep base a0 a1 (event 0) := by
    refine observedAt 0 (s := a0) running0 f0 h0 ?_
    change (a0.rip, [(false, s.regs.rdi + 0#64 + 1536#64, 8)]) = _
    rw [pc0]
    rw [BitVec.add_zero (s.regs.rdi)]
    rfl
  have f1 := fetch_site base a1 1 (by decide) image1 pc1
  have h1 : step instructions[1]! a1 = a2 :=
    instruction_effect 1 a1 running1 (fun bad => False.elim ((by decide : (1 : Nat) ≠ 15) bad))
  have o1 : ObservedStep base a1 a2 (event 1) := by
    refine observedAt 1 (s := a1) running1 f1 h1 ?_
    change (a1.rip, [(false, s.regs.rdi + 0#64 + 1528#64, 8)]) = _
    rw [pc1]
    simp only [BitVec.add_zero]
    rfl
  have f2 := fetch_site base a2 2 (by decide) image2 pc2
  have h2 : step instructions[2]! a2 = a3 :=
    instruction_effect 2 a2 running2 (fun bad => False.elim ((by decide : (2 : Nat) ≠ 15) bad))
  have o2 : ObservedStep base a2 a3 (event 2) := by
    refine observedAt 2 (s := a2) running2 f2 h2 ?_
    change (a2.rip, [(false, s.regs.rdi + 0#64 + 1376#64, 8)]) = _
    rw [pc2]
    simp only [BitVec.add_zero]
    rfl
  have f3 := fetch_site base a3 3 (by decide) image3 pc3
  have h3 : step instructions[3]! a3 = a4 :=
    instruction_effect 3 a3 running3 (fun bad => False.elim ((by decide : (3 : Nat) ≠ 15) bad))
  have o3 : ObservedStep base a3 a4 (event 3) := by
    refine observedAt 3 (s := a3) running3 f3 h3 ?_
    change (a3.rip, []) = _
    rw [pc3]
    rfl
  have f4 := fetch_site base a4 4 (by decide) image4 pc4
  have h4 : step instructions[4]! a4 = a5 :=
    instruction_effect 4 a4 running4 (fun bad => False.elim ((by decide : (4 : Nat) ≠ 15) bad))
  have o4 : ObservedStep base a4 a5 (event 4) := by
    refine observedAt 4 (s := a4) running4 f4 h4 ?_
    change (a4.rip, []) = _
    rw [pc4]
    rfl
  have f5 := fetch_site base a5 5 (by decide) image5 pc5
  have h5 : step instructions[5]! a5 = a6 :=
    instruction_effect 5 a5 running5 (fun bad => False.elim ((by decide : (5 : Nat) ≠ 15) bad))
  have o5 : ObservedStep base a5 a6 (event 5) := by
    refine observedAt 5 (s := a5) running5 f5 h5 ?_
    change (a5.rip, []) = _
    rw [pc5]
    rfl
  have f6 := fetch_site base a6 6 (by decide) image6 pc6
  have h6 : step instructions[6]! a6 = a7 :=
    instruction_effect 6 a6 running6 (fun bad => False.elim ((by decide : (6 : Nat) ≠ 15) bad))
  have o6 : ObservedStep base a6 a7 (event 6) := by
    refine observedAt 6 (s := a6) running6 f6 h6 ?_
    change (a6.rip, []) = _
    rw [pc6]
    rfl
  have f7 := fetch_site base a7 7 (by decide) image7 pc7
  have h7 : step instructions[7]! a7 = a8 :=
    instruction_effect 7 a7 running7 (fun bad => False.elim ((by decide : (7 : Nat) ≠ 15) bad))
  have o7 : ObservedStep base a7 a8 (event 7) := by
    refine observedAt 7 (s := a7) running7 f7 h7 ?_
    change (a7.rip, []) = _
    rw [pc7]
    rfl
  have f8 := fetch_site base a8 8 (by decide) image8 pc8
  have h8 : step instructions[8]! a8 = a9 :=
    instruction_effect 8 a8 running8 (fun bad => False.elim ((by decide : (8 : Nat) ≠ 15) bad))
  have o8 : ObservedStep base a8 a9 (event 8) := by
    refine observedAt 8 (s := a8) running8 f8 h8 ?_
    change (a8.rip, []) = _
    rw [pc8]
    rfl
  have f9 := fetch_site base a9 9 (by decide) image9 pc9
  have h9 : step instructions[9]! a9 = a10 :=
    instruction_effect 9 a9 running9 (fun bad => False.elim ((by decide : (9 : Nat) ≠ 15) bad))
  have o9 : ObservedStep base a9 a10 (event 9) := by
    refine observedAt 9 (s := a9) running9 f9 h9 ?_
    change (a9.rip, [(false, s.regs.rdi + 0#64 + 1368#64, 8)]) = _
    rw [pc9]
    simp only [BitVec.add_zero]
    rfl
  have f10 := fetch_site base a10 10 (by decide) image10 pc10
  have h10 : step instructions[10]! a10 = a11 :=
    instruction_effect 10 a10 running10 (fun bad => False.elim ((by decide : (10 : Nat) ≠ 15) bad))
  have o10 : ObservedStep base a10 a11 (event 10) := by
    refine observedAt 10 (s := a10) running10 f10 h10 ?_
    change (a10.rip, []) = _
    rw [pc10]
    rfl
  have f11 := fetch_site base a11 11 (by decide) image11 pc11
  have h11 : step instructions[11]! a11 = a12 :=
    instruction_effect 11 a11 running11 (fun bad => False.elim ((by decide : (11 : Nat) ≠ 15) bad))
  have o11 : ObservedStep base a11 a12 (event 11) := by
    refine observedAt 11 (s := a11) running11 f11 h11 ?_
    change (a11.rip, []) = _
    rw [pc11]
    rfl
  have f12 := fetch_site base a12 12 (by decide) image12 pc12
  have h12 : step instructions[12]! a12 = a13 :=
    instruction_effect 12 a12 running12 (fun bad => False.elim ((by decide : (12 : Nat) ≠ 15) bad))
  have o12 : ObservedStep base a12 a13 (event 12) := by
    refine observedAt 12 (s := a12) running12 f12 h12 ?_
    change (a12.rip, []) = _
    rw [pc12]
    rfl
  have f13 := fetch_site base a13 13 (by decide) image13 pc13
  have h13 : step instructions[13]! a13 = a14 :=
    instruction_effect 13 a13 running13 (fun bad => False.elim ((by decide : (13 : Nat) ≠ 15) bad))
  have o13 : ObservedStep base a13 a14 (event 13) := by
    refine observedAt 13 (s := a13) running13 f13 h13 ?_
    change (a13.rip, [(true, s.regs.rsi + 0#64 + 0#64, 8)]) = _
    rw [pc13]
    simp only [BitVec.add_zero]
    rfl
  have f14 := fetch_site base a14 14 (by decide) loaded pc14
  have h14 : step instructions[14]! a14 = a15 :=
    instruction_effect 14 a14 running14 (fun bad => False.elim ((by decide : (14 : Nat) ≠ 15) bad))
  have o14 : ObservedStep base a14 a15 (event 14) := by
    refine observedAt 14 (s := a14) running14 f14 h14 ?_
    change (a14.rip, []) = _
    rw [pc14]
    rfl
  have f15 := fetch_site base a15 15 (by decide) image15 pc15
  have h15 : step instructions[15]! a15 = a16 :=
    instruction_effect 15 a15 running15 (fun _ => ret.symm ▸ entry.returnCanonical)
  have o15 : ObservedStep base a15 a16 (event 15) := by
    refine observedAt 15 (s := a15) running15 f15 h15 ?_
    change (a15.rip, [(false, s.regs.rsp, 8)]) = _
    rw [pc15]
    rfl
  have trace16 : Retires base [] a16 a16 := .done a16
  have trace15 : Retires base ((path.drop 15).map event) a15 a16 :=
    .next o15 trace16
  have trace14 : Retires base ((path.drop 14).map event) a14 a16 :=
    .next o14 trace15
  have trace13 : Retires base ((path.drop 13).map event) a13 a16 :=
    .next o13 trace14
  have trace12 : Retires base ((path.drop 12).map event) a12 a16 :=
    .next o12 trace13
  have trace11 : Retires base ((path.drop 11).map event) a11 a16 :=
    .next o11 trace12
  have trace10 : Retires base ((path.drop 10).map event) a10 a16 :=
    .next o10 trace11
  have trace9 : Retires base ((path.drop 9).map event) a9 a16 :=
    .next o9 trace10
  have trace8 : Retires base ((path.drop 8).map event) a8 a16 :=
    .next o8 trace9
  have trace7 : Retires base ((path.drop 7).map event) a7 a16 :=
    .next o7 trace8
  have trace6 : Retires base ((path.drop 6).map event) a6 a16 :=
    .next o6 trace7
  have trace5 : Retires base ((path.drop 5).map event) a5 a16 :=
    .next o5 trace6
  have trace4 : Retires base ((path.drop 4).map event) a4 a16 :=
    .next o4 trace5
  have trace3 : Retires base ((path.drop 3).map event) a3 a16 :=
    .next o3 trace4
  have trace2 : Retires base ((path.drop 2).map event) a2 a16 :=
    .next o2 trace3
  have trace1 : Retires base ((path.drop 1).map event) a1 a16 :=
    .next o1 trace2
  have trace0 : Retires base ((path.drop 0).map event) a0 a16 :=
    .next o0 trace1
  have run16 : Runs base 0 a16 a16 := .refl a16
  have run15 : Runs base 1 a15 a16 := runNext (s := a15) running15 f15 h15 run16
  have run14 : Runs base 2 a14 a16 := runNext (s := a14) running14 f14 h14 run15
  have run13 : Runs base 3 a13 a16 := runNext (s := a13) running13 f13 h13 run14
  have run12 : Runs base 4 a12 a16 := runNext (s := a12) running12 f12 h12 run13
  have run11 : Runs base 5 a11 a16 := runNext (s := a11) running11 f11 h11 run12
  have run10 : Runs base 6 a10 a16 := runNext (s := a10) running10 f10 h10 run11
  have run9 : Runs base 7 a9 a16 := runNext (s := a9) running9 f9 h9 run10
  have run8 : Runs base 8 a8 a16 := runNext (s := a8) running8 f8 h8 run9
  have run7 : Runs base 9 a7 a16 := runNext (s := a7) running7 f7 h7 run8
  have run6 : Runs base 10 a6 a16 := runNext (s := a6) running6 f6 h6 run7
  have run5 : Runs base 11 a5 a16 := runNext (s := a5) running5 f5 h5 run6
  have run4 : Runs base 12 a4 a16 := runNext (s := a4) running4 f4 h4 run5
  have run3 : Runs base 13 a3 a16 := runNext (s := a3) running3 f3 h3 run4
  have run2 : Runs base 14 a2 a16 := runNext (s := a2) running2 f2 h2 run3
  have run1 : Runs base 15 a1 a16 := runNext (s := a1) running1 f1 h1 run2
  have run0 : Runs base 16 a0 a16 := runNext (s := a0) running0 f0 h0 run1
  have preserved (r : GPR) (keep : r ∉ ([.rax, .rcx, .rdx, .r8, .rsp] : List GPR)) :
      a16.regs.get r = s.regs.get r := by
    calc
      a16.regs.get r = a15.regs.get r := effect_keeps a15 15 r keep
      a15.regs.get r = a14.regs.get r := effect_keeps a14 14 r keep
      a14.regs.get r = a13.regs.get r := effect_keeps a13 13 r keep
      a13.regs.get r = a12.regs.get r := effect_keeps a12 12 r keep
      a12.regs.get r = a11.regs.get r := effect_keeps a11 11 r keep
      a11.regs.get r = a10.regs.get r := effect_keeps a10 10 r keep
      a10.regs.get r = a9.regs.get r := effect_keeps a9 9 r keep
      a9.regs.get r = a8.regs.get r := effect_keeps a8 8 r keep
      a8.regs.get r = a7.regs.get r := effect_keeps a7 7 r keep
      a7.regs.get r = a6.regs.get r := effect_keeps a6 6 r keep
      a6.regs.get r = a5.regs.get r := effect_keeps a5 5 r keep
      a5.regs.get r = a4.regs.get r := effect_keeps a4 4 r keep
      a4.regs.get r = a3.regs.get r := effect_keeps a3 3 r keep
      a3.regs.get r = a2.regs.get r := effect_keeps a2 2 r keep
      a2.regs.get r = a1.regs.get r := effect_keeps a1 1 r keep
      a1.regs.get r = a0.regs.get r := effect_keeps a0 0 r keep
  have frames : ambient a16 = ambient s := by
    calc
      ambient a16 = ambient a15 := (effect_frame a15 15).1
      ambient a15 = ambient a14 := (effect_frame a14 14).1
      ambient a14 = ambient a13 := (effect_frame a13 13).1
      ambient a13 = ambient a12 := (effect_frame a12 12).1
      ambient a12 = ambient a11 := (effect_frame a11 11).1
      ambient a11 = ambient a10 := (effect_frame a10 10).1
      ambient a10 = ambient a9 := (effect_frame a9 9).1
      ambient a9 = ambient a8 := (effect_frame a8 8).1
      ambient a8 = ambient a7 := (effect_frame a7 7).1
      ambient a7 = ambient a6 := (effect_frame a6 6).1
      ambient a6 = ambient a5 := (effect_frame a5 5).1
      ambient a5 = ambient a4 := (effect_frame a4 4).1
      ambient a4 = ambient a3 := (effect_frame a3 3).1
      ambient a3 = ambient a2 := (effect_frame a2 2).1
      ambient a2 = ambient a1 := (effect_frame a1 1).1
      ambient a1 = ambient a0 := (effect_frame a0 0).1
  have oracleBits : a16.oracle.bits = s.oracle.bits := by
    calc
      a16.oracle.bits = a15.oracle.bits := (effect_frame a15 15).2
      a15.oracle.bits = a14.oracle.bits := (effect_frame a14 14).2
      a14.oracle.bits = a13.oracle.bits := (effect_frame a13 13).2
      a13.oracle.bits = a12.oracle.bits := (effect_frame a12 12).2
      a12.oracle.bits = a11.oracle.bits := (effect_frame a11 11).2
      a11.oracle.bits = a10.oracle.bits := (effect_frame a10 10).2
      a10.oracle.bits = a9.oracle.bits := (effect_frame a9 9).2
      a9.oracle.bits = a8.oracle.bits := (effect_frame a8 8).2
      a8.oracle.bits = a7.oracle.bits := (effect_frame a7 7).2
      a7.oracle.bits = a6.oracle.bits := (effect_frame a6 6).2
      a6.oracle.bits = a5.oracle.bits := (effect_frame a5 5).2
      a5.oracle.bits = a4.oracle.bits := (effect_frame a4 4).2
      a4.oracle.bits = a3.oracle.bits := (effect_frame a3 3).2
      a3.oracle.bits = a2.oracle.bits := (effect_frame a2 2).2
      a2.oracle.bits = a1.oracle.bits := (effect_frame a1 1).2
      a1.oracle.bits = a0.oracle.bits := (effect_frame a0 0).2
  have rsp0 : a0.regs.rsp = s.regs.rsp := rfl
  have rsp1 : a1.regs.rsp = s.regs.rsp := (effect_keeps_stack a0 0 (by decide)).trans rsp0
  have rsp2 : a2.regs.rsp = s.regs.rsp := (effect_keeps_stack a1 1 (by decide)).trans rsp1
  have rsp3 : a3.regs.rsp = s.regs.rsp := (effect_keeps_stack a2 2 (by decide)).trans rsp2
  have rsp4 : a4.regs.rsp = s.regs.rsp := (effect_keeps_stack a3 3 (by decide)).trans rsp3
  have rsp5 : a5.regs.rsp = s.regs.rsp := (effect_keeps_stack a4 4 (by decide)).trans rsp4
  have rsp6 : a6.regs.rsp = s.regs.rsp := (effect_keeps_stack a5 5 (by decide)).trans rsp5
  have rsp7 : a7.regs.rsp = s.regs.rsp := (effect_keeps_stack a6 6 (by decide)).trans rsp6
  have rsp8 : a8.regs.rsp = s.regs.rsp := (effect_keeps_stack a7 7 (by decide)).trans rsp7
  have rsp9 : a9.regs.rsp = s.regs.rsp := (effect_keeps_stack a8 8 (by decide)).trans rsp8
  have rsp10 : a10.regs.rsp = s.regs.rsp := (effect_keeps_stack a9 9 (by decide)).trans rsp9
  have rsp11 : a11.regs.rsp = s.regs.rsp := (effect_keeps_stack a10 10 (by decide)).trans rsp10
  have rsp12 : a12.regs.rsp = s.regs.rsp := (effect_keeps_stack a11 11 (by decide)).trans rsp11
  have rsp13 : a13.regs.rsp = s.regs.rsp := (effect_keeps_stack a12 12 (by decide)).trans rsp12
  have rsp14 : a14.regs.rsp = s.regs.rsp := (effect_keeps_stack a13 13 (by decide)).trans rsp13
  have rsp15 : a15.regs.rsp = s.regs.rsp := (effect_keeps_stack a14 14 (by decide)).trans rsp14
  have returnStack : a16.regs.rsp = s.regs.rsp + 8 := by
    change a15.regs.rsp + 8 = _
    rw [rsp15]
  have finalMem : a16.mem = referenceMemory s :=
    (effect_mem a15 15 (by decide)).trans ((effect_mem a14 14 (by decide)).trans mem)
  have zeroed : a15.regs.rax = 0 := rfl
  have finalStatus : a16.regs.rax = 0 := (show a16.regs.rax = a15.regs.rax from rfl).trans zeroed
  exact ⟨a16, run0, trace0, finalStatus, ret, returnStack, running16, finalMem, preserved, frames, oracleBits⟩

end Libp2p.SeenTail.X86_64
