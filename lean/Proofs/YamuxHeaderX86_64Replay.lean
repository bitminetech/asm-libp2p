import X86.Program
import Proofs.YamuxHeaderX86_64Bytes

namespace Libp2p.YamuxHeader.X86_64
open X86

def program (base : BitVec 64) : Program :=
  ⟨(List.zip offsets instructions).map (fun (offset, instr) => (base + BitVec.ofNat 64 offset, instr))⟩

/-- Instruction-index lookup, independent from the unresolved machine-byte decoder. -/
theorem program_at (base : BitVec 64) (i : Fin 14) :
    (program base).at? (base + BitVec.ofNat 64 (offsets[i.val]'(by exact i.isLt))) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨i, bound⟩ := i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [program, Program.at?, offsets, instructions]

/-- Execute a decoded prefix; program lookup is established separately. -/
def executePrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => step (instructions[n]?.getD ⟨.ret, 1⟩) (executePrefix s n)

def PrefixReady (base : BitVec 64) (s : Cpu) (n : Nat) : Prop :=
  ∀ k, k < n → (executePrefix s k).ms = none ∧
    (executePrefix s k).rip = base + BitVec.ofNat 64 (offsets[k]?.getD 0)

theorem replayPrefix {base : BitVec 64} {s : Cpu} {n : Nat}
    (bound : n ≤ 14) (ready : PrefixReady base s n) :
    runP (program base) n s = executePrefix s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have boundN : n < 14 := by omega
    have prior : PrefixReady base s n := fun k hk => ready k (by omega)
    obtain ⟨running, pc⟩ := ready n (by omega)
    rw [runP_add, runP_succ, runP_zero, ih (by omega) prior]
    have fetched := program_at base ⟨n, boundN⟩
    have hi : n < instructions.length := by simpa [instructions] using boundN
    have ho : n < offsets.length := by simpa [offsets] using boundN
    change (program base).at? (base + BitVec.ofNat 64 (offsets[n]'(ho))) = some (instructions[n]'(hi)) at fetched
    simp only [List.getElem?_eq_getElem ho, Option.getD_some] at pc
    simp only [executePrefix, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [stepP, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, if_false, pc, fetched]

theorem executePrefix_complete (s : Cpu) : executePrefix s 14 = executeCall s := by rfl

/-- Every pre-return instruction advances to the next indexed site. -/
theorem step_ready (base : BitVec 64) (s : Cpu) (k : Nat) (bound : k < 13)
    (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (offsets[k]?.getD 0)) :
    let t := step (instructions[k]?.getD ⟨.ret, 1⟩) s
    t.ms = none ∧ t.rip = base + BitVec.ofNat 64 (offsets[k+1]?.getD 0) := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst k
  · have effect := load_r9_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := load_r10_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := load_r11_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := load_rcx_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := store_version_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := store_type_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := rotate_flags_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := store_flags_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := bswap_id_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := store_id_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := bswap_length_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := store_length_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1
  · have effect := zero_effect s running
    simpa [instructions, offsets, pc, BitVec.add_assoc] using And.intro effect.2.2.2 effect.2.1

/-- The x86 program counter reaches every pre-return site in order. -/
theorem all_ready {base : BitVec 64} {s : Cpu}
    (running : s.ms = none) (pc : s.rip = base) : PrefixReady base s 14 := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa [executePrefix, offsets] using And.intro running pc
  | succ k ih =>
    intro bound
    have prior := ih (by omega)
    have next := step_ready base (executePrefix s k) k (by omega) prior.1 prior.2
    simpa only [executePrefix] using next

/-- The indexed x86 model fetches the complete decoded call from its program. -/
theorem executeCall_runP {base : BitVec 64} {s : Cpu}
    (running : s.ms = none) (pc : s.rip = base) :
    runP (program base) 14 s = executeCall s := by
  rw [replayPrefix (by omega) (all_ready running pc), executePrefix_complete]

/-- The indexed x86 execution refines the EthLib adapter. The indexed program
is candidate-defined and still requires an independent byte-decoder binding. -/
theorem indexed_invocation_refines {base : BitVec 64} {s : Cpu}
    (running : s.ms = none) (pc : s.rip = base)
    (target : canonical ((outputMemory s).readSize .q s.regs.rsp) = true) :
    let t := runP (program base) 14 s
    t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.rip = (outputMemory s).readSize .q s.regs.rsp ∧ t.ms = none ∧
    t.mem = writeBytes s.mem s.regs.r8
      ((fromWords (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdx))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rcx))).map UInt8.toBitVec) := by
  rw [executeCall_runP running pc]
  exact invocation_refines s running target

theorem indexed_invocation_refines_disjoint {base : BitVec 64} {s : Cpu}
    (running : s.ms = none) (pc : s.rip = base)
    (apart : ∀ i, i < 8 → ∀ j, j < 12 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let t := runP (program base) 14 s
    t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
    t.mem = writeBytes s.mem s.regs.r8
      ((fromWords (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdx))
        (UInt64.ofBitVec (s.mem.readSize .q s.regs.rcx))).map UInt8.toBitVec) := by
  rw [executeCall_runP running pc]
  exact invocation_refines_disjoint s running apart target

/-- Indexed execution preserves ABI callee-saved integer registers. -/
theorem indexed_callee_saved {base : BitVec 64} {s : Cpu}
    (running : s.ms = none) (pc : s.rip = base)
    (target : canonical ((outputMemory s).readSize .q s.regs.rsp) = true) :
    let t := runP (program base) 14 s
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
    t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
    t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi := by
  rw [executeCall_runP running pc]
  exact executeCall_callee_saved s running target

/-- Indexed execution does not write any byte outside the output extent. -/
theorem indexed_memory_frame {base : BitVec 64} {s : Cpu} (a : BitVec 64)
    (running : s.ms = none) (pc : s.rip = base)
    (target : canonical ((outputMemory s).readSize .q s.regs.rsp) = true)
    (outside : ∀ i, i < 12 → a ≠ s.regs.r8 + BitVec.ofNat 64 i) :
    (runP (program base) 14 s).mem.read a = s.mem.read a := by
  rw [executeCall_runP running pc]
  obtain ⟨_, _, _, memory, _⟩ := executeCall_effect s running target
  rw [memory]
  exact outputMemory_outside s running a outside

end Libp2p.YamuxHeader.X86_64
