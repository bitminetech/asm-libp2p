import Requirements.CheckAddrX86_64

namespace Libp2p.CheckAddr.X86_64
open X86

private def logic (s : Cpu) (r : GPR) (v : Val) (len : Nat) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .q v af s.flags)).setReg .q r v).setRip (s.rip + BitVec.ofNat 64 len)

private def shiftPort (s : Cpu) : Cpu :=
  let v := s.regs.rdx
  let next := v >>> (16 : Nat)
  { s with regs := s.regs.set .rdx next
           flags := Flags.shiftFlags .shr .q v next 16
             (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
             (s.oracle.bits (s.oracle.cursor + 2)) s.flags
           oracle := { s.oracle with cursor := s.oracle.cursor + 3 }
           rip := s.rip + 4 }

def effect (i : Fin 10) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rcx (familyWord s)).setRip (s.rip + 3)
  | 1 => (s.setReg .q .rdx (portWord s)).setRip (s.rip + 4)
  | 2 => logic s .rcx (s.regs.rcx &&& 0xfffffffffffffffd#64) 4
  | 3 => logic s .rcx (s.regs.rcx ^^^ 4#64) 4
  | 4 => shiftPort s
  | 5 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0)
      |>.setRip (s.rip + 2)
  | 6 => logic s .rcx (s.regs.rcx ||| s.regs.rdx) 3
  | 7 => (s.setReg .b .rax (if s.flags.zf then 0 else 1)).setRip (s.rip + 3)
  | 8 =>
    let a := s.getReg .d .rax
    ((s.setFlags (Flags.add .d a a s.flags)).setReg .d .rax (Value.trunc .d (a + a))).setRip (s.rip + 2)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option linter.unusedSimpArgs false in
theorem instruction_effect (i : Fin 10) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 9 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    simp [instructions, sites, step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem,
      Ea.addr, Ea.offset, Regs.get, effect, logic, field, familyWord, portWord, familyOffset, portOffset,
      show Size.q.mask = BitVec.allOnes 64 from rfl, BitVec.and_allOnes,
      Flags.addResult, Value.signExt, BitVec.signExtend_eq]
  · have count : Flags.shiftCount .q 16#8 = 16 := rfl
    rw [count, if_neg (by decide : (16 : Nat) ≠ 0)]
    rfl
  · rfl
  · have condition : Cc.ne.eval s.flags = !s.flags.zf := rfl
    rw [condition]
    cases s.flags.zf <;> rfl
  · simp [returning rfl, running, Cpu.setRip, Cpu.setReg]

end Libp2p.CheckAddr.X86_64
