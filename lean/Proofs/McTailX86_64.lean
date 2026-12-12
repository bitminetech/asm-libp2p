import Proofs.McTailX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.McTail.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)

private theorem disjoint_output {base : Val} {s : Cpu} (_entry : Entry base s)
    (part : Fin 2) (p : Val) (apart : ¬ InOutput p s.regs.rsi) (m : Mem) (v : Val) :
    (m.writeSize .q (s.regs.rsi + BitVec.ofNat 64 (8 * part.val)) v).read p = m.read p := by
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro i inside equal
  exact apart ⟨⟨8 * part.val + i, by omega⟩, by simpa [BitVec.ofNat_add, BitVec.add_assoc] using equal⟩

private theorem writeLeavesImage {base : Val} {s : Cpu} (entry : Entry base s) (m : Mem)
    (before : ImageLoaded base m) (part : Fin 2) (v : Val) :
    ImageLoaded base (m.writeSize .q (s.regs.rsi + BitVec.ofNat 64 (8 * part.val)) v) := by
  unfold ImageLoaded at *
  rw [← before]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [disjoint_output entry part _ _ m v]
  rintro ⟨j, same⟩
  exact entry.codeSeparate j ⟨i, inside⟩ same.symm

private theorem writeLeavesReturn {base : Val} {s : Cpu} (entry : Entry base s) (m : Mem)
    (part : Fin 2) (v : Val) :
    (m.writeSize .q (s.regs.rsi + BitVec.ofNat 64 (8 * part.val)) v).readSize .q s.regs.rsp =
      m.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  apply disjoint_output entry part
  rintro ⟨j, same⟩
  exact entry.outputSeparate j ⟨i, inside⟩ same.symm

private theorem observeAt {base state output stack : Val} {s : Cpu} (i : Fin 19)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base state output stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base state output stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

private theorem runNext {base : Val} {s t final : Cpu} {i : Instr} {n : Nat}
    (running : s.ms = none) (fetched : fetch base s = some i)
    (executed : step i s = t) (tail : Runs base n t final) : Runs base (n + 1) s final :=
  .step running fetched (executed.symm ▸ tail)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Runs base 19 s final ∧ Retires base (callTrace base s) s final ∧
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
  let a17 := effect 16 a16
  let a18 := effect 17 a17
  let a19 := effect 18 a18
  let event := eventAt base s.regs.rdi s.regs.rsi s.regs.rsp
  let row := adjustedRow (countWord s) (headWord s) (usedWord s)
  let mask := signMask (-usedWord s)
  have result : ((row * strideWord s + entriesWord s) &&& mask, row &&& mask) =
      (resultOffset s, resultIndex s) :=
    scalarResult_eq _ _ _ _ _ entry.layout.table.countBound entry.layout.headBound entry.layout.usedBound
  have matchOffset := congrArg Prod.fst result
  have matchIndex := congrArg Prod.snd result
  dsimp only at matchOffset matchIndex
  have first : a15.regs.rax = resultOffset s := by
    change (strideWord s * row + entriesWord s) &&& mask = resultOffset s
    rw [BitVec.mul_comm (strideWord s)]
    exact matchOffset
  have second : a15.regs.rdx = resultIndex s := by
    change row &&& mask = resultIndex s
    exact matchIndex
  have memFirst : a16.mem = s.mem.writeSize .q s.regs.rsi (resultOffset s) := by
    change s.mem.writeSize .q s.regs.rsi a15.regs.rax = _
    rw [first]
  have mem : a17.mem = referenceMemory s := by
    change a16.mem.writeSize .q (s.regs.rsi + 8) a15.regs.rdx = _
    rw [memFirst, second]
    rfl
  have loadedFirst : ImageLoaded base a16.mem := by
    rw [memFirst]
    simpa using writeLeavesImage entry s.mem entry.loaded 0 (resultOffset s)
  have loaded : ImageLoaded base a17.mem := by
    rw [mem, referenceMemory, ← memFirst]
    exact writeLeavesImage entry a16.mem loadedFirst 1 (resultIndex s)
  have ret : a18.mem.readSize .q a18.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change a17.mem.readSize .q s.regs.rsp = _
    rw [mem, referenceMemory]
    have secondWrite := writeLeavesReturn entry
      (s.mem.writeSize .q s.regs.rsi (resultOffset s)) 1 (resultIndex s)
    change ((s.mem.writeSize .q s.regs.rsi (resultOffset s)).writeSize .q
      (s.regs.rsi + 8) (resultIndex s)).readSize .q s.regs.rsp =
      (s.mem.writeSize .q s.regs.rsi (resultOffset s)).readSize .q s.regs.rsp at secondWrite
    rw [secondWrite]
    simpa using writeLeavesReturn entry s.mem 0 (resultOffset s)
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
  have pc9 : a9.rip = base + 44#64 := by
    change a8.rip + 7#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have pc10 : a10.rip = base + 48#64 := by
    change a9.rip + 4#64 = _
    rw [pc9, BitVec.add_assoc]
    rfl
  have pc11 : a11.rip = base + 55#64 := by
    change a10.rip + 7#64 = _
    rw [pc10, BitVec.add_assoc]
    rfl
  have pc12 : a12.rip = base + 58#64 := by
    change a11.rip + 3#64 = _
    rw [pc11, BitVec.add_assoc]
    rfl
  have pc13 : a13.rip = base + 62#64 := by
    change a12.rip + 4#64 = _
    rw [pc12, BitVec.add_assoc]
    rfl
  have pc14 : a14.rip = base + 65#64 := by
    change a13.rip + 3#64 = _
    rw [pc13, BitVec.add_assoc]
    rfl
  have pc15 : a15.rip = base + 68#64 := by
    change a14.rip + 3#64 = _
    rw [pc14, BitVec.add_assoc]
    rfl
  have pc16 : a16.rip = base + 71#64 := by
    change a15.rip + 3#64 = _
    rw [pc15, BitVec.add_assoc]
    rfl
  have pc17 : a17.rip = base + 75#64 := by
    change a16.rip + 4#64 = _
    rw [pc16, BitVec.add_assoc]
    rfl
  have pc18 : a18.rip = base + 77#64 := by
    change a17.rip + 2#64 = _
    rw [pc17, BitVec.add_assoc]
    rfl
  have f0 := fetch_site base a0 0 (by decide) entry.loaded pc0
  have h0 : step instructions[0]! a0 = a1 :=
    instruction_effect 0 a0 entry.running (fun bad => False.elim ((by decide : (0 : Nat) ≠ 18) bad))
  have o0 : ObservedStep base a0 a1 (event 0) := by
    rw [← h0]
    apply observeAt 0 (s := a0) entry.running f0
    change (a0.rip, [(false, s.regs.rdi + 0#64 + 1552#64, 8)]) = _
    rw [pc0]
    simp [event, eventAt, offsets, usedField]
  have f1 := fetch_site base a1 1 (by decide) entry.loaded pc1
  have h1 : step instructions[1]! a1 = a2 :=
    instruction_effect 1 a1 entry.running (fun bad => False.elim ((by decide : (1 : Nat) ≠ 18) bad))
  have o1 : ObservedStep base a1 a2 (event 1) := by
    rw [← h1]
    apply observeAt 1 (s := a1) entry.running f1
    change (a1.rip, [(false, s.regs.rdi + 0#64 + 1544#64, 8)]) = _
    rw [pc1]
    simp [event, eventAt, offsets, usedField, headField, capacityField, strideField, entriesField,
      McArgs.capacityField, McArgs.strideField, McArgs.entriesField] <;> decide +kernel
  have f2 := fetch_site base a2 2 (by decide) entry.loaded pc2
  have h2 : step instructions[2]! a2 = a3 :=
    instruction_effect 2 a2 entry.running (fun bad => False.elim ((by decide : (2 : Nat) ≠ 18) bad))
  have o2 : ObservedStep base a2 a3 (event 2) := by
    rw [← h2]
    apply observeAt 2 (s := a2) entry.running f2
    change (a2.rip, [(false, s.regs.rdi + 0#64 + 1400#64, 8)]) = _
    rw [pc2]
    simp [event, eventAt, offsets, usedField, headField, capacityField, strideField, entriesField,
      McArgs.capacityField, McArgs.strideField, McArgs.entriesField] <;> decide +kernel
  have f3 := fetch_site base a3 3 (by decide) entry.loaded pc3
  have h3 : step instructions[3]! a3 = a4 :=
    instruction_effect 3 a3 entry.running (fun bad => False.elim ((by decide : (3 : Nat) ≠ 18) bad))
  have o3 : ObservedStep base a3 a4 (event 3) := by
    rw [← h3]
    apply observeAt 3 (s := a3) entry.running f3
    change (a3.rip, []) = _
    rw [pc3]
    rfl
  have f4 := fetch_site base a4 4 (by decide) entry.loaded pc4
  have h4 : step instructions[4]! a4 = a5 :=
    instruction_effect 4 a4 entry.running (fun bad => False.elim ((by decide : (4 : Nat) ≠ 18) bad))
  have o4 : ObservedStep base a4 a5 (event 4) := by
    rw [← h4]
    apply observeAt 4 (s := a4) entry.running f4
    change (a4.rip, []) = _
    rw [pc4]
    rfl
  have f5 := fetch_site base a5 5 (by decide) entry.loaded pc5
  have h5 : step instructions[5]! a5 = a6 :=
    instruction_effect 5 a5 entry.running (fun bad => False.elim ((by decide : (5 : Nat) ≠ 18) bad))
  have o5 : ObservedStep base a5 a6 (event 5) := by
    rw [← h5]
    apply observeAt 5 (s := a5) entry.running f5
    change (a5.rip, []) = _
    rw [pc5]
    rfl
  have f6 := fetch_site base a6 6 (by decide) entry.loaded pc6
  have h6 : step instructions[6]! a6 = a7 :=
    instruction_effect 6 a6 entry.running (fun bad => False.elim ((by decide : (6 : Nat) ≠ 18) bad))
  have o6 : ObservedStep base a6 a7 (event 6) := by
    rw [← h6]
    apply observeAt 6 (s := a6) entry.running f6
    change (a6.rip, []) = _
    rw [pc6]
    rfl
  have f7 := fetch_site base a7 7 (by decide) entry.loaded pc7
  have h7 : step instructions[7]! a7 = a8 :=
    instruction_effect 7 a7 entry.running (fun bad => False.elim ((by decide : (7 : Nat) ≠ 18) bad))
  have o7 : ObservedStep base a7 a8 (event 7) := by
    rw [← h7]
    apply observeAt 7 (s := a7) entry.running f7
    change (a7.rip, []) = _
    rw [pc7]
    rfl
  have f8 := fetch_site base a8 8 (by decide) entry.loaded pc8
  have h8 : step instructions[8]! a8 = a9 :=
    instruction_effect 8 a8 entry.running (fun bad => False.elim ((by decide : (8 : Nat) ≠ 18) bad))
  have o8 : ObservedStep base a8 a9 (event 8) := by
    rw [← h8]
    apply observeAt 8 (s := a8) entry.running f8
    change (a8.rip, [(false, s.regs.rdi + 0#64 + 1416#64, 8)]) = _
    rw [pc8]
    simp [event, eventAt, offsets, usedField, headField, capacityField, strideField, entriesField,
      McArgs.capacityField, McArgs.strideField, McArgs.entriesField] <;> decide +kernel
  have f9 := fetch_site base a9 9 (by decide) entry.loaded pc9
  have h9 : step instructions[9]! a9 = a10 :=
    instruction_effect 9 a9 entry.running (fun bad => False.elim ((by decide : (9 : Nat) ≠ 18) bad))
  have o9 : ObservedStep base a9 a10 (event 9) := by
    rw [← h9]
    apply observeAt 9 (s := a9) entry.running f9
    change (a9.rip, []) = _
    rw [pc9]
    rfl
  have f10 := fetch_site base a10 10 (by decide) entry.loaded pc10
  have h10 : step instructions[10]! a10 = a11 :=
    instruction_effect 10 a10 entry.running (fun bad => False.elim ((by decide : (10 : Nat) ≠ 18) bad))
  have o10 : ObservedStep base a10 a11 (event 10) := by
    rw [← h10]
    apply observeAt 10 (s := a10) entry.running f10
    change (a10.rip, [(false, s.regs.rdi + 0#64 + 1392#64, 8)]) = _
    rw [pc10]
    simp [event, eventAt, offsets, usedField, headField, capacityField, strideField, entriesField,
      McArgs.capacityField, McArgs.strideField, McArgs.entriesField] <;> decide +kernel
  have f11 := fetch_site base a11 11 (by decide) entry.loaded pc11
  have h11 : step instructions[11]! a11 = a12 :=
    instruction_effect 11 a11 entry.running (fun bad => False.elim ((by decide : (11 : Nat) ≠ 18) bad))
  have o11 : ObservedStep base a11 a12 (event 11) := by
    rw [← h11]
    apply observeAt 11 (s := a11) entry.running f11
    change (a11.rip, []) = _
    rw [pc11]
    rfl
  have f12 := fetch_site base a12 12 (by decide) entry.loaded pc12
  have h12 : step instructions[12]! a12 = a13 :=
    instruction_effect 12 a12 entry.running (fun bad => False.elim ((by decide : (12 : Nat) ≠ 18) bad))
  have o12 : ObservedStep base a12 a13 (event 12) := by
    rw [← h12]
    apply observeAt 12 (s := a12) entry.running f12
    change (a12.rip, []) = _
    rw [pc12]
    rfl
  have f13 := fetch_site base a13 13 (by decide) entry.loaded pc13
  have h13 : step instructions[13]! a13 = a14 :=
    instruction_effect 13 a13 entry.running (fun bad => False.elim ((by decide : (13 : Nat) ≠ 18) bad))
  have o13 : ObservedStep base a13 a14 (event 13) := by
    rw [← h13]
    apply observeAt 13 (s := a13) entry.running f13
    change (a13.rip, []) = _
    rw [pc13]
    rfl
  have f14 := fetch_site base a14 14 (by decide) entry.loaded pc14
  have h14 : step instructions[14]! a14 = a15 :=
    instruction_effect 14 a14 entry.running (fun bad => False.elim ((by decide : (14 : Nat) ≠ 18) bad))
  have o14 : ObservedStep base a14 a15 (event 14) := by
    rw [← h14]
    apply observeAt 14 (s := a14) entry.running f14
    change (a14.rip, []) = _
    rw [pc14]
    rfl
  have f15 := fetch_site base a15 15 (by decide) entry.loaded pc15
  have h15 : step instructions[15]! a15 = a16 :=
    instruction_effect 15 a15 entry.running (fun bad => False.elim ((by decide : (15 : Nat) ≠ 18) bad))
  have o15 : ObservedStep base a15 a16 (event 15) := by
    rw [← h15]
    apply observeAt 15 (s := a15) entry.running f15
    change (a15.rip, [(true, s.regs.rsi + 0#64 + 0#64, 8)]) = _
    rw [pc15]
    simp [event, eventAt, offsets, usedField, headField, capacityField, strideField, entriesField,
      McArgs.capacityField, McArgs.strideField, McArgs.entriesField] <;> decide +kernel
  have f16 := fetch_site base a16 16 (by decide) loadedFirst pc16
  have h16 : step instructions[16]! a16 = a17 :=
    instruction_effect 16 a16 entry.running (fun bad => False.elim ((by decide : (16 : Nat) ≠ 18) bad))
  have o16 : ObservedStep base a16 a17 (event 16) := by
    rw [← h16]
    apply observeAt 16 (s := a16) entry.running f16
    change (a16.rip, [(true, s.regs.rsi + 0#64 + 8#64, 8)]) = _
    rw [pc16]
    simp [event, eventAt, offsets, usedField, headField, capacityField, strideField, entriesField,
      McArgs.capacityField, McArgs.strideField, McArgs.entriesField] <;> decide +kernel
  have f17 := fetch_site base a17 17 (by decide) loaded pc17
  have h17 : step instructions[17]! a17 = a18 :=
    instruction_effect 17 a17 entry.running (fun bad => False.elim ((by decide : (17 : Nat) ≠ 18) bad))
  have o17 : ObservedStep base a17 a18 (event 17) := by
    rw [← h17]
    apply observeAt 17 (s := a17) entry.running f17
    change (a17.rip, []) = _
    rw [pc17]
    rfl
  have f18 := fetch_site base a18 18 (by decide) loaded pc18
  have h18 : step instructions[18]! a18 = a19 :=
    instruction_effect 18 a18 entry.running (fun _ => ret.symm ▸ entry.returnCanonical)
  have o18 : ObservedStep base a18 a19 (event 18) := by
    rw [← h18]
    apply observeAt 18 (s := a18) entry.running f18
    change (a18.rip, [(false, s.regs.rsp, 8)]) = _
    rw [pc18]
    rfl
  have trace19 : Retires base [] a19 a19 := .done a19
  have trace18 : Retires base (event 18 :: []) a18 a19 :=
    .next o18 trace19
  have trace17 : Retires base (event 17 :: event 18 :: []) a17 a19 :=
    .next o17 trace18
  have trace16 : Retires base (event 16 :: event 17 :: event 18 :: []) a16 a19 :=
    .next o16 trace17
  have trace15 : Retires base (event 15 :: event 16 :: event 17 :: event 18 :: []) a15 a19 :=
    .next o15 trace16
  have trace14 : Retires base (event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a14 a19 :=
    .next o14 trace15
  have trace13 : Retires base (event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a13 a19 :=
    .next o13 trace14
  have trace12 : Retires base (event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a12 a19 :=
    .next o12 trace13
  have trace11 : Retires base (event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a11 a19 :=
    .next o11 trace12
  have trace10 : Retires base (event 10 :: event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a10 a19 :=
    .next o10 trace11
  have trace9 : Retires base (event 9 :: event 10 :: event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a9 a19 :=
    .next o9 trace10
  have trace8 : Retires base (event 8 :: event 9 :: event 10 :: event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a8 a19 :=
    .next o8 trace9
  have trace7 : Retires base (event 7 :: event 8 :: event 9 :: event 10 :: event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a7 a19 :=
    .next o7 trace8
  have trace6 : Retires base (event 6 :: event 7 :: event 8 :: event 9 :: event 10 :: event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a6 a19 :=
    .next o6 trace7
  have trace5 : Retires base (event 5 :: event 6 :: event 7 :: event 8 :: event 9 :: event 10 :: event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a5 a19 :=
    .next o5 trace6
  have trace4 : Retires base (event 4 :: event 5 :: event 6 :: event 7 :: event 8 :: event 9 :: event 10 :: event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a4 a19 :=
    .next o4 trace5
  have trace3 : Retires base (event 3 :: event 4 :: event 5 :: event 6 :: event 7 :: event 8 :: event 9 :: event 10 :: event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a3 a19 :=
    .next o3 trace4
  have trace2 : Retires base (event 2 :: event 3 :: event 4 :: event 5 :: event 6 :: event 7 :: event 8 :: event 9 :: event 10 :: event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a2 a19 :=
    .next o2 trace3
  have trace1 : Retires base (event 1 :: event 2 :: event 3 :: event 4 :: event 5 :: event 6 :: event 7 :: event 8 :: event 9 :: event 10 :: event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a1 a19 :=
    .next o1 trace2
  have trace0 : Retires base (event 0 :: event 1 :: event 2 :: event 3 :: event 4 :: event 5 :: event 6 :: event 7 :: event 8 :: event 9 :: event 10 :: event 11 :: event 12 :: event 13 :: event 14 :: event 15 :: event 16 :: event 17 :: event 18 :: []) a0 a19 :=
    .next o0 trace1
  have run19 : Runs base 0 a19 a19 := .refl a19
  have run18 : Runs base 1 a18 a19 := runNext (s := a18) entry.running f18 h18 run19
  have run17 : Runs base 2 a17 a19 := runNext (s := a17) entry.running f17 h17 run18
  have run16 : Runs base 3 a16 a19 := runNext (s := a16) entry.running f16 h16 run17
  have run15 : Runs base 4 a15 a19 := runNext (s := a15) entry.running f15 h15 run16
  have run14 : Runs base 5 a14 a19 := runNext (s := a14) entry.running f14 h14 run15
  have run13 : Runs base 6 a13 a19 := runNext (s := a13) entry.running f13 h13 run14
  have run12 : Runs base 7 a12 a19 := runNext (s := a12) entry.running f12 h12 run13
  have run11 : Runs base 8 a11 a19 := runNext (s := a11) entry.running f11 h11 run12
  have run10 : Runs base 9 a10 a19 := runNext (s := a10) entry.running f10 h10 run11
  have run9 : Runs base 10 a9 a19 := runNext (s := a9) entry.running f9 h9 run10
  have run8 : Runs base 11 a8 a19 := runNext (s := a8) entry.running f8 h8 run9
  have run7 : Runs base 12 a7 a19 := runNext (s := a7) entry.running f7 h7 run8
  have run6 : Runs base 13 a6 a19 := runNext (s := a6) entry.running f6 h6 run7
  have run5 : Runs base 14 a5 a19 := runNext (s := a5) entry.running f5 h5 run6
  have run4 : Runs base 15 a4 a19 := runNext (s := a4) entry.running f4 h4 run5
  have run3 : Runs base 16 a3 a19 := runNext (s := a3) entry.running f3 h3 run4
  have run2 : Runs base 17 a2 a19 := runNext (s := a2) entry.running f2 h2 run3
  have run1 : Runs base 18 a1 a19 := runNext (s := a1) entry.running f1 h1 run2
  have run0 : Runs base 19 a0 a19 := runNext (s := a0) entry.running f0 h0 run1
  refine ⟨a19, run0, trace0, rfl, ret, rfl, entry.running, mem, ?_, rfl, rfl⟩
  · intro r keep
    cases r <;> first | rfl | simp at keep

end Libp2p.McTail.X86_64
