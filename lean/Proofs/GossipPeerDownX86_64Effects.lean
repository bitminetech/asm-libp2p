import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.GossipPeerDownX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.GossipPeerDown.X86_64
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

def effect (i : Fin 61) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 56 s.flags)).setReg .q .rsp (s.regs.rsp-56)).setRip (s.rip+4)
  | 1 => (s.setReg .q .rax (s.regs.rsi+8)).setRip (s.rip+4)
  | 2 => store s (s.regs.rsp+8) s.regs.rax 5
  | 3 => (s.setReg .q .rax (s.regs.rdi+920)).setRip (s.rip+7)
  | 4 => store s (s.regs.rsp+16) s.regs.rax 5
  | 5 => load s .rax (s.regs.rsi+16) 4
  | 6 => store s (s.regs.rsp+24) s.regs.rax 5
  | 7 => load s .rax (s.regs.rsi+24) 4
  | 8 => plus s .rax s.regs.rax s.regs.rdi 3
  | 9 => store s (s.regs.rsp+32) s.regs.rax 5
  | 10 => load s .rax (s.regs.rsi+32) 4
  | 11 => plus s .rax s.regs.rax s.regs.rdi 3
  | 12 => store s (s.regs.rsp+40) s.regs.rax 5
  | 13 => callEffect (-4175) s
  | 14 => load s .rax (s.regs.rsp+24) 5
  | 15 =>
    let v := s.regs.rax
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 16 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 174) else s.setRip (s.rip+6)
  | 17 => load s .rdi (s.regs.rsp+32) 5
  | 18 => load s .rsi (s.regs.rsp+40) 5
  | 19 => load s .rax s.regs.rsi 3
  | 20 =>
    let v := s.regs.rax
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 21 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 116) else s.setRip (s.rip+2)
  | 22 => load s .rax s.regs.rdi 3
  | 23 =>
    let v := s.regs.rax &&& 2
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rax v).setRip (s.rip+4)
  | 24 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 25) else s.setRip (s.rip+2)
  | 25 => load s .rdx (s.regs.rsp+8) 5
  | 26 => load s .rcx (s.regs.rsp+16) 5
  | 27 => callEffect 8777 s
  | 28 => load s .rdi (s.regs.rsp+32) 5
  | 29 => load s .rsi (s.regs.rsp+40) 5
  | 30 => load s .rax s.regs.rdi 3
  | 31 => (s.setReg .q .rcx s.regs.rax).setRip (s.rip+3)
  | 32 =>
    let v := s.regs.rcx &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rcx v).setRip (s.rip+4)
  | 33 => load s .rdx (s.regs.rsi+312) 7
  | 34 => ((s.setFlags (Flags.sub .q s.regs.rdx s.regs.rcx s.flags)).setReg .q .rdx (s.regs.rdx-s.regs.rcx)).setRip (s.rip+3)
  | 35 => store s (s.regs.rsi+312) s.regs.rdx 7
  | 36 => shiftRight s .rax s.regs.rax 2 4
  | 37 =>
    let v := s.regs.rax &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rax v).setRip (s.rip+4)
  | 38 => load s .r8 (s.regs.rsi+296) 7
  | 39 => ((s.setFlags (Flags.sub .q s.regs.r8 s.regs.rax s.flags)).setReg .q .r8 (s.regs.r8-s.regs.rax)).setRip (s.rip+3)
  | 40 => store s (s.regs.rsi+296) s.regs.r8 7
  | 41 => zero s .rax 2
  | 42 => store s s.regs.rdi s.regs.rax 3
  | 43 => load s .rcx (s.regs.rsi+8) 4
  | 44 => load s .r9 (s.regs.rsi+288) 7
  | 45 =>
    let v := s.regs.rcx ||| s.regs.rdx
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rcx v).setRip (s.rip+3)
  | 46 =>
    let v := s.regs.rcx ||| s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rcx v).setRip (s.rip+3)
  | 47 =>
    let v := s.regs.rcx ||| s.regs.r8
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rcx v).setRip (s.rip+3)
  | 48 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 3) else s.setRip (s.rip+2)
  | 49 => store s s.regs.rsi s.regs.rax 3
  | 50 => plus s .rdi s.regs.rdi 64 4
  | 51 => plus s .rsi s.regs.rsi 456 7
  | 52 => store s (s.regs.rsp+32) s.regs.rdi 5
  | 53 => store s (s.regs.rsp+40) s.regs.rsi 5
  | 54 => load s .rax (s.regs.rsp+24) 5
  | 55 => ((s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+4)
  | 56 => store s (s.regs.rsp+24) s.regs.rax 5
  | 57 => s.setRip (s.rip + 5 + (-188))
  | 58 => zero s .rax 2
  | 59 => plus s .rsp s.regs.rsp 56 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 61).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 61).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 61).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 61).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 61).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 61).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 61).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 61).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 61).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 61).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 61).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 61).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 61).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 61).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 61).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 61).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 61).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 61).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 61).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 61).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 61).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 61).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 61).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 61).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 61).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 61).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 61).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 61).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 61).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 61).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 61).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 61).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 61).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 61).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 61).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 61).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 61).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 61).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 61).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 61).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 61).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 61).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 61).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 61).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 61).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 61).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 61).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 61).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 61).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 61).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 61).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 61).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 61).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 61).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 61).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 61).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 61).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 61).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 61).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 61).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 61).val = 60 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_gossip_departure_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.GossipPeerDown.X86_64
