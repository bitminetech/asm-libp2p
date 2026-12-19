import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.OnDisconnectX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.OnDisconnect.X86_64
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

def plus (s : Cpu) (d : GPR) (a v n : Word) :=
  ((s.setFlags (Flags.add .q a v s.flags)).setReg .q d (a+v)).setRip (s.rip+n)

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

def effect (i : Fin 45) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 104 s.flags)).setReg .q .rsp (s.regs.rsp-104)).setRip (s.rip+4)
  | 1 => store s (s.regs.rsp+16) s.regs.rdi 5
  | 2 => store s (s.regs.rsp+24) s.regs.rdx 5
  | 3 => store s (s.regs.rsp+32) s.regs.rcx 5
  | 4 => store s (s.regs.rsp+56) s.regs.rsi 5
  | 5 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 6 => callEffect (-25330) s
  | 7 => load s .r8 (s.regs.rsp+48) 5
  | 8 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 9 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 148) else s.setRip (s.rip+6)
  | 10 => load s .rdi (s.regs.rsp+16) 5
  | 11 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 12 => load s .r8 (s.regs.r8+8) 4
  | 13 => (s.setReg .q .r9 1680).setRip (s.rip+7)
  | 14 => ShellSize.X86_64.multiplied s .r8 s.regs.r8 s.regs.r9 4
  | 15 => load s .r9 (s.regs.rdi+1296) 7
  | 16 => plus s .r8 s.regs.r8 s.regs.r9 3
  | 17 => store s (s.regs.rsp+72) s.regs.r8 5
  | 18 => load s .rsi (s.regs.rsp+56) 5
  | 19 => load s .r9 s.regs.rsi 3
  | 20 => shiftLeft s .r9 s.regs.r9 32 4
  | 21 => shiftRight s .r9 s.regs.r9 32 4
  | 22 => store s (s.regs.rsp+64) s.regs.r9 5
  | 23 => (s.setReg .q .r9 7).setRip (s.rip+7)
  | 24 => store s (s.regs.rsp+40) s.regs.r9 5
  | 25 => load s .rdi (s.regs.rsp+16) 5
  | 26 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 27 => (s.setReg .q .rdx (s.regs.rsp+80)).setRip (s.rip+5)
  | 28 => callEffect 5156 s
  | 29 => load s .r8 (s.regs.rsp+80) 5
  | 30 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 31 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 5) else s.setRip (s.rip+2)
  | 32 => load s .r8 (s.regs.rsp+72) 5
  | 33 => store s (s.regs.rsp+48) s.regs.r8 5
  | 34 => load s .rdi (s.regs.rsp+16) 5
  | 35 => (s.setReg .q .rsi (s.regs.rsp+40)).setRip (s.rip+5)
  | 36 => load s .rdx (s.regs.rsp+24) 5
  | 37 => load s .rcx (s.regs.rsp+32) 5
  | 38 => callEffect 246 s
  | 39 => load s .r8 (s.regs.rsp+80) 5
  | 40 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 41 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + (-77)) else s.setRip (s.rip+2)
  | 42 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 43 => plus s .rsp s.regs.rsp 104 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 45).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 45).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 45).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 45).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 45).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 45).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 45).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 45).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 45).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 45).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 45).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 45).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 45).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 45).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 45).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 45).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 45).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 45).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 45).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 45).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 45).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 45).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 45).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 45).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 45).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 45).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 45).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 45).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 45).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 45).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 45).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 45).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 45).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 45).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 45).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 45).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 45).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 45).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 45).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 45).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 45).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 45).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 45).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 45).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 45).val = 44 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_on_disconnect_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.OnDisconnect.X86_64
