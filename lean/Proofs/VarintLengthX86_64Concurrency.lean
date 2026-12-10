import Proofs.VarintLengthX86_64

namespace Libp2p.VarintLength.X86_64
open X86
set_option linter.unusedSimpArgs false

/-- Bytewise memory equivalence and disjoint write commutation adapted from
asm-discv5 Discv5ENREndpointX86_64Concurrency. -/
def ReadEq (m n : Mem) : Prop := ∀ a, m.read a = n.read a

theorem readEq_patch {m m' : Mem} (same : ReadEq m m') (a : Val) (b : BitVec 8) :
    ReadEq (m.write a b) (m'.write a b) := by
  intro p
  by_cases eq : p = a
  · subst p
    simp
  · simpa only [Mem.read_write_ne _ _ _ _ eq] using same p

theorem write_commute (m : Mem) (a p : Val) (b v : BitVec 8) (apart : a ≠ p) :
    ReadEq ((m.write a b).write p v) ((m.write p v).write a b) := by
  intro q
  by_cases left : q = a
  · subst q
    simp [apart]
  · by_cases right : q = p
    · subst q
      simp [apart.symm]
    · simp [left, right]

theorem writeN_commute {m m' : Mem} {a : Val} {b : BitVec 8}
    (same : ReadEq m' (m.write a b)) (p v : Val) (n : Nat)
    (away : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    ReadEq (m'.writeN p v n) ((m.writeN p v n).write a b) := by
  induction n generalizing m m' p v with
  | zero => exact same
  | succ n ih =>
    have head : a ≠ p := by simpa using away 0 (by omega)
    have tail (i : Nat) (inside : i < n) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact away (1+i) (by omega)
    let w := v.setWidth 8
    have edge : ReadEq (m'.write p w) ((m.write p w).write a b) :=
      fun q => (readEq_patch same p w q).trans (write_commute m a p b w head q)
    exact ih edge _ _ tail


/-- A peer state differs only by one disjoint byte store, up to memory reads. -/
def RelatedPatch (original patched : Cpu) (a : Val) (b : BitVec 8) : Prop :=
  patched = {original with mem := patched.mem} ∧ ReadEq patched.mem (original.mem.write a b)

theorem may_readN {m m' : Mem} (p : Val) (n : Nat)
    (same : ∀ i, i < n → m.read (p + BitVec.ofNat 64 i) = m'.read (p + BitVec.ofNat 64 i)) :
    m.readN p n = m'.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have front : m.read p = m'.read p := by simpa using same 0 (by omega)
    have rest (i : Nat) (inside : i < n) :
        m.read (p + 1#64 + BitVec.ofNat 64 i) = m'.read (p + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + i) (by omega)
    simp only [Mem.readN, front]
    exact congrArg (fun v : Val => (v <<< 8) ||| (m'.read p).setWidth 64) (ih _ rest)

theorem observe_mem (s : Cpu) (m : Mem) (i : Instr) :
    observe {s with mem := m} i = observe s i := by
  unfold observe
  split <;> rfl

theorem load_mem_change (s : Cpu) (m : Mem) (running : s.ms = none)
    (input : m.readSize .q s.regs.rdi = s.mem.readSize .q s.regs.rdi) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ {s with mem := m} =
      {step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset,
    Value.writeView, input]

theorem store_state (s : Cpu) (running : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ s =
      {s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax, rip := s.rip + 3#64} := by
  have full (v : BitVec 64) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, full]

theorem return_mem_change (s : Cpu) (m : Mem) (running : s.ms = none)
    (stack : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp) :
    step ⟨.ret, 1⟩ {s with mem := m} = {step ⟨.ret, 1⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get,
    Cpu.halt, stack]
  split <;> rfl

theorem neutral_mem (s : Cpu) (m : Mem) (inst : Instr) (running : s.ms = none)
    (leaf : inst ∈ instructions) (neutral : (observe s inst).read = none ∧ (observe s inst).write = none) :
    step inst {s with mem := m} = {step inst s with mem := m} := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try simp [observe] at neutral
  all_goals simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Ea.offset]
  all_goals split <;> simp_all
  all_goals split <;> rfl

end Libp2p.VarintLength.X86_64
