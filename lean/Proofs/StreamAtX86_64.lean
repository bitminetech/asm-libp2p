import Proofs.StreamAtX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.StreamAt.X86_64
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

private theorem observeAt {base input table output stack : Val} {s : Cpu} (i : Fin 5)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base input table output stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base input table output stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Runs base 5 s final ∧ Retires base (callTrace base s) s final ∧
      final.regs.rax = 0 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = referenceMemory s ∧
      (∀ r : GPR, r ∉ ([.rax, .rsp] : List GPR) → final.regs.get r = s.regs.get r) ∧
      ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits := by
  let a := effect 0 s
  let b := effect 1 a
  let c := effect 2 b
  let d := effect 3 c
  let final := effect 4 d
  let event := eventAt base s.regs.rsi (tableField s) s.regs.rdx s.regs.rsp
  have pushed : b.regs.rax = resultOffset s := by
    change indexValue s * 368#64 + tableStart s = _
    rw [BitVec.add_comm]
    exact scalarOffset _ _
  have mem : c.mem = referenceMemory s := by
    change s.mem.writeSize .q s.regs.rdx b.regs.rax = _
    rw [pushed]
    rfl
  have loaded : ImageLoaded base c.mem := by rw [mem]; exact writeLeavesImage base s entry _
  have ret : d.mem.readSize .q d.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change c.mem.readSize .q s.regs.rsp = _
    rw [mem]
    exact writeLeavesReturn base s entry _
  have pc0 : s.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : a.rip = base + 7#64 := congrArg (· + 7) entry.pc
  have pc2 : b.rip = base + 14#64 := by
    change a.rip + 7#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : c.rip = base + 17#64 := by
    change b.rip + 3#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : d.rip = base + 19#64 := by
    change c.rip + 2#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have f0 := fetch_site base s 0 (by decide) entry.loaded pc0
  have f1 := fetch_site base a 1 (by decide) entry.loaded pc1
  have f2 := fetch_site base b 2 (by decide) entry.loaded pc2
  have f3 := fetch_site base c 3 (by decide) loaded pc3
  have f4 := fetch_site base d 4 (by decide) loaded pc4
  have h0 : step instructions[0]! s = a :=
    instruction_effect 0 s entry.running (fun bad => False.elim ((by decide : (0 : Nat) ≠ 4) bad))
  have h1 : step instructions[1]! a = b :=
    instruction_effect 1 a entry.running (fun bad => False.elim ((by decide : (1 : Nat) ≠ 4) bad))
  have h2 : step instructions[2]! b = c :=
    instruction_effect 2 b entry.running (fun bad => False.elim ((by decide : (2 : Nat) ≠ 4) bad))
  have h3 : step instructions[3]! c = d :=
    instruction_effect 3 c entry.running (fun bad => False.elim ((by decide : (3 : Nat) ≠ 4) bad))
  have h4 : step instructions[4]! d = final :=
    instruction_effect 4 d entry.running (fun _ => ret.symm ▸ entry.returnCanonical)
  have o0 : ObservedStep base s a (event 0) := by
    rw [← h0]
    apply observeAt 0 (s := s) entry.running f0
    change (s.rip, [(false, s.regs.rsi + 0#64 + 0#64, 8)]) = _
    simp [pc0, eventAt, offsets]
  have o1 : ObservedStep base a b (event 1) := by
    rw [← h1]
    apply observeAt 1 (s := a) entry.running f1
    change (a.rip, [(false, s.regs.rdi + 0#64 + 1312#64, 8)]) = _
    rw [pc1, BitVec.add_zero]
    rfl
  have o2 : ObservedStep base b c (event 2) := by
    rw [← h2]
    apply observeAt 2 (s := b) entry.running f2
    change (b.rip, [(true, s.regs.rdx + 0#64 + 0#64, 8)]) = _
    rw [pc2, BitVec.add_zero, BitVec.add_zero]
    rfl
  have o3 : ObservedStep base c d (event 3) := by
    rw [← h3]
    apply observeAt 3 (s := c) entry.running f3
    change (c.rip, []) = _
    rw [pc3]
    rfl
  have o4 : ObservedStep base d final (event 4) := by
    rw [← h4]
    apply observeAt 4 (s := d) entry.running f4
    change (d.rip, [(false, s.regs.rsp, 8)]) = _
    rw [pc4]
    rfl
  refine ⟨final, ?_, .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.done _))))),
    rfl, ret, rfl, entry.running, mem, ?_, rfl, rfl⟩
  · apply Runs.step (s := s) entry.running f0
    rw [h0]
    apply Runs.step (s := a) entry.running f1
    rw [h1]
    apply Runs.step (s := b) entry.running f2
    rw [h2]
    apply Runs.step (s := c) entry.running f3
    rw [h3]
    apply Runs.step (s := d) entry.running f4
    rw [h4]
    exact .refl _
  · intro r keep
    cases r <;> first | rfl | simp at keep

end Libp2p.StreamAt.X86_64
