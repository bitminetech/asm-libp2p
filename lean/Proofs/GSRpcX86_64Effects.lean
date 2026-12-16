import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.GSRpcX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.GSRpc.X86_64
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

def effect (i : Fin 57) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 24 s.flags)).setReg .q .rsp (s.regs.rsp-24)).setRip (s.rip+4)
  | 1 => store s s.regs.rsp s.regs.rdi 4
  | 2 => store s (s.regs.rsp+8) s.regs.rsi 5
  | 3 => load s .rdx (s.regs.rsi+16) 4
  | 4 => (s.setReg .q .rcx s.regs.rdx).setRip (s.rip+3)
  | 5 => plus s .rcx s.regs.rcx 1 4
  | 6 => plus s .rcx s.regs.rcx 1 4
  | 7 => shiftRight s .rdx s.regs.rdx 7 4
  | 8 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 9 => branch s .ne (-13)
  | 10 => store s (s.regs.rsi+32) s.regs.rcx 4
  | 11 => (s.setReg .q .rdx s.regs.rcx).setRip (s.rip+3)
  | 12 => plus s .rcx s.regs.rcx 1 4
  | 13 => shiftRight s .rdx s.regs.rdx 7 4
  | 14 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 15 => branch s .ne (-13)
  | 16 => store s (s.regs.rsi+8) s.regs.rcx 4
  | 17 => callEffect (-2434) s
  | 18 => load s .rsi (s.regs.rsp+8) 5
  | 19 => load s .rdx s.regs.rsi 3
  | 20 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 21 => branch s .e (112)
  | 22 => load s .rdi s.regs.rsp 4
  | 23 => plus s .rdx s.regs.rdx 24 4
  | 24 => plus s .rdx s.regs.rdx s.regs.rdi 3
  | 25 => load s .rcx (s.regs.rsi+32) 4
  | 26 => cmp s .q s.regs.rcx 128 7
  | 27 => branch s .b (21)
  | 28 => (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)
  | 29 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax ||| 128) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax ||| 128)).setRip (s.rip+6)
  | 30 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rax.setWidth 8)} : Cpu).setRip (s.rip+2)
  | 31 => plus s .rdx s.regs.rdx 1 4
  | 32 => shiftRight s .rcx s.regs.rcx 7 4
  | 33 => s.setRipChecked (s.rip+2-30)
  | 34 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.setWidth 8)} : Cpu).setRip (s.rip+2)
  | 35 => plus s .rdx s.regs.rdx 1 4
  | 36 => load s .rcx (s.regs.rsi+24) 4
  | 37 => shiftLeft s .rcx s.regs.rcx 3 4
  | 38 => plus s .rcx s.regs.rcx 2 4
  | 39 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.setWidth 8)} : Cpu).setRip (s.rip+2)
  | 40 => plus s .rdx s.regs.rdx 1 4
  | 41 => load s .rcx (s.regs.rsi+16) 4
  | 42 => cmp s .q s.regs.rcx 128 7
  | 43 => branch s .b (21)
  | 44 => (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)
  | 45 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax ||| 128) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax ||| 128)).setRip (s.rip+6)
  | 46 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rax.setWidth 8)} : Cpu).setRip (s.rip+2)
  | 47 => plus s .rdx s.regs.rdx 1 4
  | 48 => shiftRight s .rcx s.regs.rcx 7 4
  | 49 => s.setRipChecked (s.rip+2-30)
  | 50 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.setWidth 8)} : Cpu).setRip (s.rip+2)
  | 51 => plus s .rdx s.regs.rdx 1 4
  | 52 => ((s.setFlags (Flags.sub .q s.regs.rdx s.regs.rdi s.flags)).setReg .q .rdx (s.regs.rdx-s.regs.rdi)).setRip (s.rip+3)
  | 53 => store s (s.regs.rsi+8) s.regs.rdx 4
  | 54 => zero s .rax 2
  | 55 => plus s .rsp s.regs.rsp 24 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_gs_rpc_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, shiftRight, shiftLeft, cmp, zero, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.GSRpc.X86_64
