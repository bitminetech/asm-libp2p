import Proofs.StreamConnX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.StreamConn.X86_64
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

private theorem observeAt {base input owner table output stack : Val} {s : Cpu} (i : Fin 7)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base input owner table output stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base input owner table output stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Runs base 7 s final ∧ Retires base (callTrace base s) s final ∧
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
  let event := eventAt base s.regs.rsi (ownerAddress s) (tableField s) s.regs.rdx s.regs.rsp
  have pushed : a4.regs.rax = resultOffset s := by
    change indexValue s * 1680#64 + tableStart s = _
    rw [BitVec.add_comm]
    exact scalarOffset _ _
  have mem : a5.mem = referenceMemory s := by
    change s.mem.writeSize .q s.regs.rdx a4.regs.rax = _
    rw [pushed]
    rfl
  have loaded : ImageLoaded base a5.mem := by rw [mem]; exact writeLeavesImage base s entry _
  have ret : a6.mem.readSize .q a6.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change a5.mem.readSize .q s.regs.rsp = _
    rw [mem]
    exact writeLeavesReturn base s entry _
  have pc0 : a0.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : a1.rip = base + 3#64 := by
    change a0.rip + 3#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : a2.rip = base + 7#64 := by
    change a1.rip + 4#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : a3.rip = base + 15#64 := by
    change a2.rip + 8#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : a4.rip = base + 22#64 := by
    change a3.rip + 7#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : a5.rip = base + 25#64 := by
    change a4.rip + 3#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have pc6 : a6.rip = base + 27#64 := by
    change a5.rip + 2#64 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have f0 := fetch_site base a0 0 (by decide) entry.loaded pc0
  have f1 := fetch_site base a1 1 (by decide) entry.loaded pc1
  have f2 := fetch_site base a2 2 (by decide) entry.loaded pc2
  have f3 := fetch_site base a3 3 (by decide) entry.loaded pc3
  have f4 := fetch_site base a4 4 (by decide) entry.loaded pc4
  have f5 := fetch_site base a5 5 (by decide) loaded pc5
  have f6 := fetch_site base a6 6 (by decide) loaded pc6
  have h0 : step instructions[0]! a0 = a1 :=
    instruction_effect 0 a0 entry.running (fun bad => False.elim ((by decide : (0 : Nat) ≠ 6) bad))
  have h1 : step instructions[1]! a1 = a2 :=
    instruction_effect 1 a1 entry.running (fun bad => False.elim ((by decide : (1 : Nat) ≠ 6) bad))
  have h2 : step instructions[2]! a2 = a3 :=
    instruction_effect 2 a2 entry.running (fun bad => False.elim ((by decide : (2 : Nat) ≠ 6) bad))
  have h3 : step instructions[3]! a3 = a4 :=
    instruction_effect 3 a3 entry.running (fun bad => False.elim ((by decide : (3 : Nat) ≠ 6) bad))
  have h4 : step instructions[4]! a4 = a5 :=
    instruction_effect 4 a4 entry.running (fun bad => False.elim ((by decide : (4 : Nat) ≠ 6) bad))
  have h5 : step instructions[5]! a5 = a6 :=
    instruction_effect 5 a5 entry.running (fun bad => False.elim ((by decide : (5 : Nat) ≠ 6) bad))
  have h6 : step instructions[6]! a6 = a7 :=
    instruction_effect 6 a6 entry.running (fun _ => ret.symm ▸ entry.returnCanonical)
  have o0 : ObservedStep base a0 a1 (event 0) := by
    rw [← h0]
    apply observeAt 0 (s := a0) entry.running f0
    change (a0.rip, [(false, s.regs.rsi + 0#64 + 0#64, 8)]) = _
    rw [pc0]
    simp [eventAt, offsets]
  have o1 : ObservedStep base a1 a2 (event 1) := by
    rw [← h1]
    apply observeAt 1 (s := a1) entry.running f1
    change (a1.rip, []) = _
    rw [pc1]
    rfl
  have o2 : ObservedStep base a2 a3 (event 2) := by
    rw [← h2]
    apply observeAt 2 (s := a2) entry.running f2
    change (a2.rip, [(false, (s.regs.rdi + inputOffset s) + 0#64 + 8#64, 8)]) = _
    rw [pc2]
    simp only [BitVec.add_zero] <;> rfl
  have o3 : ObservedStep base a3 a4 (event 3) := by
    rw [← h3]
    apply observeAt 3 (s := a3) entry.running f3
    change (a3.rip, [(false, s.regs.rdi + 0#64 + 1296#64, 8)]) = _
    rw [pc3]
    simp only [BitVec.add_zero] <;> rfl
  have o4 : ObservedStep base a4 a5 (event 4) := by
    rw [← h4]
    apply observeAt 4 (s := a4) entry.running f4
    change (a4.rip, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
    rw [pc4]
    simp only [BitVec.add_zero] <;> rfl
  have o5 : ObservedStep base a5 a6 (event 5) := by
    rw [← h5]
    apply observeAt 5 (s := a5) entry.running f5
    change (a5.rip, []) = _
    rw [pc5]
    rfl
  have o6 : ObservedStep base a6 a7 (event 6) := by
    rw [← h6]
    apply observeAt 6 (s := a6) entry.running f6
    change (a6.rip, [(false, s.regs.rsp, 8)]) = _
    rw [pc6]
    rfl
  refine ⟨a7, ?_, .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.done _))))))),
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
    exact .refl _
  · intro r keep
    cases r <;> first | rfl | simp at keep

end Libp2p.StreamConn.X86_64
