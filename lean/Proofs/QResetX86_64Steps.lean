import Requirements.QResetX86_64
import Proofs.QEventX86_64Steps

namespace Libp2p.QReset.X86_64
open X86
open QEvent.X86_64 (load store)
variable [Placement]

set_option linter.unusedSimpArgs false

def jump (s : Cpu) : Cpu :=
  ({s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5)} : Cpu).setRip (s.rip + 5 + callDelta)

def effect (i : Fin 17) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 72 s.flags)).setReg .q .rsp (p - 72)).setRip (s.rip + 4)
  | 1 => load s .rsi s.regs.rsi 3
  | 2 => store s (p + 56) s.regs.rdi 5
  | 3 => store s (p + 64) s.regs.rsi 5
  | 4 => store s (p + 32) 6 9
  | 5 => store s (p + 40) 32 9
  | 6 => (s.setReg .q .rsi (p + 32)).setRip (s.rip + 5)
  | 7 => (s.setReg .q .rdx (p + 48)).setRip (s.rip + 5)
  | 8 => jump s
  | 9 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip + 3)
  | 10 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip + 2 + 19) else s.setRip (s.rip + 2)
  | 11 => load s .rcx (p + 56) 5
  | 12 =>
    let n := s.mem.readSize .q (p + 48)
    ((s.setFlags (Flags.add .q s.regs.rcx n s.flags)).setReg .q .rcx (s.regs.rcx + n)).setRip (s.rip + 5)
  | 13 => load s .rdx (p + 64) 5
  | 14 => store s (s.regs.rcx + 16) s.regs.rdx 4
  | 15 => ((s.setFlags (Flags.add .q p 72 s.flags)).setReg .q .rsp (p + 72)).setRip (s.rip + 4)
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem instruction_effect (i : Fin 17) (s : Cpu) (running : s.ms = none)
    (callable : i.val = 8 → canonical (s.rip + 5 + callDelta) = true)
    (returning : i.val = 16 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by
    have h := i.isLt
    omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [show (0 : Fin 17).val = 0 by rfl,
      show (1 : Fin 17).val = 1 by rfl,
      show (2 : Fin 17).val = 2 by rfl,
      show (3 : Fin 17).val = 3 by rfl,
      show (4 : Fin 17).val = 4 by rfl,
      show (5 : Fin 17).val = 5 by rfl,
      show (6 : Fin 17).val = 6 by rfl,
      show (7 : Fin 17).val = 7 by rfl,
      show (8 : Fin 17).val = 8 by rfl,
      show (9 : Fin 17).val = 9 by rfl,
      show (10 : Fin 17).val = 10 by rfl,
      show (11 : Fin 17).val = 11 by rfl,
      show (12 : Fin 17).val = 12 by rfl,
      show (13 : Fin 17).val = 13 by rfl,
      show (14 : Fin 17).val = 14 by rfl,
      show (15 : Fin 17).val = 15 by rfl,
      show (16 : Fin 17).val = 16 by rfl] at *
  all_goals try
    simp [instructions, sites, setup, finish, X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, effect, load, store,
      jump, Cpu.push, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, List.getElem_cons_succ, List.getElem_cons_zero, getElem!_pos, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, callable, returning]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
  all_goals try simp
  have callCanonical : canonical (s.rip + (5#64 + callDelta)) = true :=
    (BitVec.add_assoc _ _ _) ▸ callable trivial
  rw [callCanonical]
  rfl

 theorem wrapper_step {base : Val} {s t : Cpu} {e : Event} (i : Fin 17) (loaded : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = site base i.val)
    (effect : X86.step instructions[i.val]! s = t)
    (access : observed s instructions[i.val]! = e) : Step base s t e := by
  subst t e
  exact Step.wrapper i live pc (fetch_site base s i loaded pc)

end Libp2p.QReset.X86_64
