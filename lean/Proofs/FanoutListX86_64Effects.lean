import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.FanoutListX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.FanoutList.X86_64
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

def effect (i : Fin 57) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 88 s.flags)).setReg .q .rsp (s.regs.rsp-88)).setRip (s.rip+4)
  | 1 => store s s.regs.rsp s.regs.rdi 4
  | 2 => store s (s.regs.rsp+8) s.regs.rsi 5
  | 3 => store s (s.regs.rsp+16) s.regs.rdx 5
  | 4 => store s (s.regs.rsp+24) s.regs.rcx 5
  | 5 => store s (s.regs.rsp+32) s.regs.r8 5
  | 6 => store s (s.regs.rsp+40) s.regs.r9 5
  | 7 => load s .rax s.regs.rdx 3
  | 8 => store s (s.regs.rsp+48) s.regs.rax 5
  | 9 => load s .rax (s.regs.rdx+16) 4
  | 10 => store s (s.regs.rsp+56) s.regs.rax 5
  | 11 => load s .rax (s.regs.rdx+40) 4
  | 12 => store s (s.regs.r8+304) s.regs.rax 7
  | 13 => load s .rax (s.regs.r8+296) 7
  | 14 =>
    let v := s.regs.rax
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 15 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 142) else s.setRip (s.rip+6)
  | 16 => store s (s.regs.rdx+16) 0 8
  | 17 => callEffect (-3850) s
  | 18 => load s .rsi (s.regs.rsp+16) 5
  | 19 => load s .rdi (s.regs.rsp+24) 5
  | 20 => load s .rax s.regs.rsi 3
  | 21 => store s (s.regs.rsp+64) 0 9
  | 22 => store s (s.regs.rsp+72) s.regs.rax 5
  | 23 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 24 => load s .rdx (s.regs.rsp+40) 5
  | 25 => callEffect (-67268) s
  | 26 => load s .rdi s.regs.rsp 4
  | 27 => load s .rsi (s.regs.rsp+8) 5
  | 28 => load s .rdx (s.regs.rsp+16) 5
  | 29 => load s .rcx (s.regs.rsp+24) 5
  | 30 => load s .r8 (s.regs.rsp+32) 5
  | 31 => load s .r9 (s.regs.rsp+56) 5
  | 32 => load s .rax (s.regs.rsp+72) 5
  | 33 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r9 s.flags)).setRip (s.rip+3)
  | 34 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 3) else s.setRip (s.rip+2)
  | 35 => (s.setReg .q .r9 s.regs.rax).setRip (s.rip+3)
  | 36 => store s (s.regs.r8+296) s.regs.r9 7
  | 37 => load s .r8 (s.regs.rdx+8) 4
  | 38 => zero s .rax 2
  | 39 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r9 s.flags)).setRip (s.rip+3)
  | 40 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 27) else s.setRip (s.rip+2)
  | 41 => (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rcx+s.regs.rax*4))).setRip (s.rip+4)
  | 42 => ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r8 4
  | 43 => plus s .r10 s.regs.r10 s.regs.rsi 3
  | 44 => load s .r11 s.regs.r10 3
  | 45 =>
    let v := s.regs.r11 ||| 4
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+4)
  | 46 => store s s.regs.r10 s.regs.r11 3
  | 47 => plus s .rax s.regs.rax 1 4
  | 48 => s.setRip (s.rip + 2 + (-32))
  | 49 => load s .rax (s.regs.rsp+48) 5
  | 50 => store s s.regs.rdx s.regs.rax 3
  | 51 => store s (s.regs.rdx+16) 4 8
  | 52 => (s.setReg .q .rax 18442240474082181120).setRip (s.rip+10)
  | 53 => store s (s.regs.rdx+32) s.regs.rax 4
  | 54 => callEffect (-4014) s
  | 55 => plus s .rsp s.regs.rsp 88 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 57).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 57).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 57).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 57).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 57).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 57).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 57).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 57).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 57).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 57).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 57).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 57).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 57).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 57).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 57).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 57).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 57).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 57).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 57).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 57).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 57).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 57).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 57).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 57).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 57).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 57).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 57).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 57).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 57).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 57).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 57).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 57).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 57).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 57).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 57).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 57).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 57).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 57).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 57).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 57).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 57).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 57).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 57).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 57).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 57).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 57).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 57).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 57).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 57).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 57).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 57).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 57).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 57).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 57).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 57).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 57).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 57).val = 56 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_fanout_list_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.FanoutList.X86_64
