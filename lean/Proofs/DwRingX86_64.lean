import Proofs.DwRingX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.DwRing.X86_64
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

private theorem observeAt {base input state output stack : Val} {s : Cpu} (i : Fin 8)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base input state output stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base input state output stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Runs base 8 s final ∧ Retires base (callTrace base s) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s ∧
      (∀ r : GPR, r ∉ ([.rax, .rsp] : List GPR) → final.regs.get r = s.regs.get r) ∧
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
  let event := eventAt base s.regs.rsi s.regs.rdi s.regs.rdx s.regs.rsp
  have pushed : a5.regs.rax = resultOffset s := by
    let p := ringSlots s * peerIndex s
    change ((p + p * 2) <<< (4 : Nat)) + tableStart s = _
    have three : p + p * 2 = p * 3 := calc
      _ = p * (1#64) + p * (2#64) := by rw [BitVec.mul_one]; rfl
      _ = p * (1 + 2) := BitVec.mul_add.symm
      _ = p * 3 := rfl
    rw [three, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]
    change p * BitVec.ofNat 64 recordSize + tableStart s = _
    dsimp [p]
    rw [BitVec.mul_comm (ringSlots s), BitVec.add_comm _ (tableStart s), scalarOffset]
    rfl
  have mem : a6.mem = referenceMemory s := by
    change s.mem.writeSize .q s.regs.rdx a5.regs.rax = _
    rw [pushed]
    rfl
  have loaded : ImageLoaded base a6.mem := by rw [mem]; exact writeLeavesImage base s entry _
  have ret : a7.mem.readSize .q a7.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change a6.mem.readSize .q s.regs.rsp = _
    rw [mem]
    exact writeLeavesReturn base s entry _
  have pc0 : a0.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : a1.rip = base + 7#64 := by change a0.rip + 7#64 = _; rw [pc0, BitVec.add_assoc]; rfl
  have pc2 : a2.rip = base + 11#64 := by change a1.rip + 4#64 = _; rw [pc1, BitVec.add_assoc]; rfl
  have pc3 : a3.rip = base + 15#64 := by change a2.rip + 4#64 = _; rw [pc2, BitVec.add_assoc]; rfl
  have pc4 : a4.rip = base + 19#64 := by change a3.rip + 4#64 = _; rw [pc3, BitVec.add_assoc]; rfl
  have pc5 : a5.rip = base + 26#64 := by change a4.rip + 7#64 = _; rw [pc4, BitVec.add_assoc]; rfl
  have pc6 : a6.rip = base + 29#64 := by change a5.rip + 3#64 = _; rw [pc5, BitVec.add_assoc]; rfl
  have pc7 : a7.rip = base + 31#64 := by change a6.rip + 2#64 = _; rw [pc6, BitVec.add_assoc]; rfl
  have f0 := fetch_site base a0 0 (by decide) entry.loaded pc0
  have f1 := fetch_site base a1 1 (by decide) entry.loaded pc1
  have f2 := fetch_site base a2 2 (by decide) entry.loaded pc2
  have f3 := fetch_site base a3 3 (by decide) entry.loaded pc3
  have f4 := fetch_site base a4 4 (by decide) entry.loaded pc4
  have f5 := fetch_site base a5 5 (by decide) entry.loaded pc5
  have f6 := fetch_site base a6 6 (by decide) loaded pc6
  have f7 := fetch_site base a7 7 (by decide) loaded pc7
  have h0 : step instructions[0]! a0 = a1 := instruction_effect 0 a0 entry.running (fun bad => False.elim ((by decide : (0 : Nat) ≠ 7) bad))
  have h1 : step instructions[1]! a1 = a2 := instruction_effect 1 a1 entry.running (fun bad => False.elim ((by decide : (1 : Nat) ≠ 7) bad))
  have h2 : step instructions[2]! a2 = a3 := instruction_effect 2 a2 entry.running (fun bad => False.elim ((by decide : (2 : Nat) ≠ 7) bad))
  have h3 : step instructions[3]! a3 = a4 := instruction_effect 3 a3 entry.running (fun bad => False.elim ((by decide : (3 : Nat) ≠ 7) bad))
  have h4 : step instructions[4]! a4 = a5 := instruction_effect 4 a4 entry.running (fun bad => False.elim ((by decide : (4 : Nat) ≠ 7) bad))
  have h5 : step instructions[5]! a5 = a6 := instruction_effect 5 a5 entry.running (fun bad => False.elim ((by decide : (5 : Nat) ≠ 7) bad))
  have h6 : step instructions[6]! a6 = a7 := instruction_effect 6 a6 entry.running (fun bad => False.elim ((by decide : (6 : Nat) ≠ 7) bad))
  have h7 : step instructions[7]! a7 = a8 := instruction_effect 7 a7 entry.running (fun _ => ret.symm ▸ entry.returnCanonical)
  have o0 : ObservedStep base a0 a1 (event 0) := by
    rw [← h0]
    apply observeAt 0 (s := a0) entry.running f0
    change (a0.rip, [(false, s.regs.rdi + 0#64 + 1176#64, 8)]) = _
    rw [pc0]
    simp [event, eventAt, offsets, BitVec.add_zero, ringSlotsField, ringOffsetField] <;> rfl
  have o1 : ObservedStep base a1 a2 (event 1) := by
    rw [← h1]
    apply observeAt 1 (s := a1) entry.running f1
    change (a1.rip, [(false, s.regs.rsi + 0#64 + 0#64, 8)]) = _
    rw [pc1]
    simp [event, eventAt, offsets, BitVec.add_zero, ringSlotsField, ringOffsetField] <;> rfl
  have o2 : ObservedStep base a2 a3 (event 2) := by
    rw [← h2]
    apply observeAt 2 (s := a2) entry.running f2
    change (a2.rip, []) = _
    rw [pc2]
    simp [event, eventAt, offsets, BitVec.add_zero, ringSlotsField, ringOffsetField] <;> rfl
  have o3 : ObservedStep base a3 a4 (event 3) := by
    rw [← h3]
    apply observeAt 3 (s := a3) entry.running f3
    change (a3.rip, []) = _
    rw [pc3]
    simp [event, eventAt, offsets, BitVec.add_zero, ringSlotsField, ringOffsetField] <;> rfl
  have o4 : ObservedStep base a4 a5 (event 4) := by
    rw [← h4]
    apply observeAt 4 (s := a4) entry.running f4
    change (a4.rip, [(false, s.regs.rdi + 0#64 + 1480#64, 8)]) = _
    rw [pc4]
    simp [event, eventAt, offsets, BitVec.add_zero, ringSlotsField, ringOffsetField] <;> rfl
  have o5 : ObservedStep base a5 a6 (event 5) := by
    rw [← h5]
    apply observeAt 5 (s := a5) entry.running f5
    change (a5.rip, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
    rw [pc5]
    simp [event, eventAt, offsets, BitVec.add_zero, ringSlotsField, ringOffsetField] <;> rfl
  have o6 : ObservedStep base a6 a7 (event 6) := by
    rw [← h6]
    apply observeAt 6 (s := a6) entry.running f6
    change (a6.rip, []) = _
    rw [pc6]
    simp [event, eventAt, offsets, BitVec.add_zero, ringSlotsField, ringOffsetField] <;> rfl
  have o7 : ObservedStep base a7 a8 (event 7) := by
    rw [← h7]
    apply observeAt 7 (s := a7) entry.running f7
    change (a7.rip, [(false, s.regs.rsp, 8)]) = _
    rw [pc7]
    simp [event, eventAt, offsets, BitVec.add_zero, ringSlotsField, ringOffsetField] <;> rfl
  refine ⟨a8, ?_, (.next o0 <| .next o1 <| .next o2 <| .next o3 <| .next o4 <| .next o5 <| .next o6 <| .next o7 <| .done _),
    rfl, ret, rfl, entry.running, mem, ?_, rfl, rfl⟩
  · apply Runs.step (s := a0) entry.running f0
    rw [h0]
    apply Runs.step (s := a1) entry.running f1
    rw [h1]
    apply Runs.step (s := a2) entry.running f2
    rw [h2]
    apply Runs.step (s := a3) entry.running f3
    rw [h3]
    apply Runs.step (s := a4) entry.running f4
    rw [h4]
    apply Runs.step (s := a5) entry.running f5
    rw [h5]
    apply Runs.step (s := a6) entry.running f6
    rw [h6]
    apply Runs.step (s := a7) entry.running f7
    rw [h7]
    exact .refl _
  · intro r keep
    cases r <;> first | rfl | simp at keep

end Libp2p.DwRing.X86_64
