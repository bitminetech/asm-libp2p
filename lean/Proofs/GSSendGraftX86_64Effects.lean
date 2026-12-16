import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.GSSendGraftX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.GSSendGraft.X86_64
open X86
set_option linter.unusedSimpArgs false

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (callDelta : Val) (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if cc.eval s.flags then s.setRipChecked (s.rip + 2#64 + delta) else s.setRip (s.rip + 2#64)

def zero (s : Cpu) (reg : GPR) (len : Nat) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .d 0 af s.flags)).setReg .d reg 0).setRip (s.rip + BitVec.ofNat 64 len)

def shiftRight (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a >>> n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .shr .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def shiftLeft (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a <<< n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .shl .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def cmp (s : Cpu) (size : Size) (left right : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub size left right s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

def plus (s : Cpu) (d : GPR) (a v n : Word) :=
  ((s.setFlags (Flags.add .q a v s.flags)).setReg .q d (a+v)).setRip (s.rip+n)

def effect (i : Fin 75) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 24 s.flags)).setReg .q .rsp (s.regs.rsp-24)).setRip (s.rip+4)
  | 1 => store s s.regs.rsp s.regs.rdi 4
  | 2 => store s (s.regs.rsp+8) s.regs.rsi 5
  | 3 => load s .rdx (s.regs.rsi+48) 4
  | 4 => plus s .rdx s.regs.rdx s.regs.rdi 3
  | 5 => load s .rdx (s.regs.rdx+16) 4
  | 6 => (s.setReg .q .rcx s.regs.rdx).setRip (s.rip+3)
  | 7 => plus s .rcx s.regs.rcx 1 4
  | 8 => plus s .rcx s.regs.rcx 1 4
  | 9 => shiftRight s .rdx s.regs.rdx 7 4
  | 10 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 11 => branch s .ne (-13)
  | 12 => store s (s.regs.rsi+56) s.regs.rcx 4
  | 13 => (s.setReg .q .rdx s.regs.rcx).setRip (s.rip+3)
  | 14 => plus s .rcx s.regs.rcx 1 4
  | 15 => plus s .rcx s.regs.rcx 1 4
  | 16 => shiftRight s .rdx s.regs.rdx 7 4
  | 17 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 18 => branch s .ne (-13)
  | 19 => store s (s.regs.rsi+16) s.regs.rcx 4
  | 20 => (s.setReg .d .rdx 3).setRip (s.rip+5)
  | 21 => store s (s.regs.rsi+24) s.regs.rdx 4
  | 22 => callEffect 55722 s
  | 23 => load s .rsi (s.regs.rsp+8) 5
  | 24 => load s .rdx (s.regs.rsi+8) 4
  | 25 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 26 => if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+162) else s.setRip (s.rip+6)
  | 27 => load s .rdi s.regs.rsp 4
  | 28 => plus s .rdx s.regs.rdx s.regs.rdi 3
  | 29 => ({s with mem := s.mem.write s.regs.rdx 26} : Cpu).setRip (s.rip+3)
  | 30 => plus s .rdx s.regs.rdx 1 4
  | 31 => load s .rcx (s.regs.rsi+56) 4
  | 32 => cmp s .q s.regs.rcx 128 7
  | 33 => branch s .b (21)
  | 34 => (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)
  | 35 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax ||| 128) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax ||| 128)).setRip (s.rip+6)
  | 36 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rax.truncate 8)} : Cpu).setRip (s.rip+2)
  | 37 => plus s .rdx s.regs.rdx 1 4
  | 38 => shiftRight s .rcx s.regs.rcx 7 4
  | 39 => s.setRipChecked (s.rip+2-30)
  | 40 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip+2)
  | 41 => plus s .rdx s.regs.rdx 1 4
  | 42 => ({s with mem := s.mem.write s.regs.rdx 10} : Cpu).setRip (s.rip+3)
  | 43 => plus s .rdx s.regs.rdx 1 4
  | 44 => load s .rcx (s.regs.rsi+48) 4
  | 45 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 46 => load s .rcx (s.regs.rcx+16) 4
  | 47 => cmp s .q s.regs.rcx 128 7
  | 48 => branch s .b (21)
  | 49 => (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)
  | 50 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax ||| 128) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax ||| 128)).setRip (s.rip+6)
  | 51 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rax.truncate 8)} : Cpu).setRip (s.rip+2)
  | 52 => plus s .rdx s.regs.rdx 1 4
  | 53 => shiftRight s .rcx s.regs.rcx 7 4
  | 54 => s.setRipChecked (s.rip+2-30)
  | 55 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip+2)
  | 56 => plus s .rdx s.regs.rdx 1 4
  | 57 => load s .rcx (s.regs.rsi+48) 4
  | 58 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 59 => load s .rax (s.regs.rcx+16) 4
  | 60 => plus s .rcx s.regs.rcx 32 4
  | 61 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 62 => branch s .e (21)
  | 63 => (s.setReg .d .r8 ((s.mem.read s.regs.rcx).setWidth 64)).setRip (s.rip+4)
  | 64 => ({s with mem := s.mem.write s.regs.rdx (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip+3)
  | 65 => plus s .rcx s.regs.rcx 1 4
  | 66 => plus s .rdx s.regs.rdx 1 4
  | 67 => ((s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+4)
  | 68 => s.setRipChecked (s.rip+2-26)
  | 69 => load s .rcx (s.regs.rsi+40) 4
  | 70 => store s (s.regs.rsi+8) s.regs.rcx 4
  | 71 => callEffect (-1546) s
  | 72 => zero s .rax 2
  | 73 => plus s .rsp s.regs.rsp 24 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_gs_send_graft_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, shiftRight, shiftLeft, cmp, zero, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.GSSendGraft.X86_64
