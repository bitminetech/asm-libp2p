import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.PeerDownX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.PeerDown.X86_64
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

def effect (i : Fin 69) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 88 s.flags)).setReg .q .rsp (s.regs.rsp-88)).setRip (s.rip+4)
  | 1 => store s (s.regs.rsp+48) s.regs.rdi 5
  | 2 => store s (s.regs.rsp+56) s.regs.rsi 5
  | 3 => store s (s.regs.rsp+64) s.regs.rdx 5
  | 4 => load s .rax (s.regs.rsi+40) 4
  | 5 => plus s .rax s.regs.rax s.regs.rdi 3
  | 6 => store s (s.regs.rsp+72) s.regs.rax 5
  | 7 => callEffect (-37028) s
  | 8 => store s s.regs.rsp 80 8
  | 9 => store s (s.regs.rsp+8) 8 9
  | 10 => load s .rdi (s.regs.rsp+64) 5
  | 11 => (s.setReg .q .rsi s.regs.rsp).setRip (s.rip+3)
  | 12 => callEffect (-92882) s
  | 13 =>
    let v := s.regs.rax
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 14 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 110) else s.setRip (s.rip+2)
  | 15 => load s .rdx (s.regs.rsp+64) 5
  | 16 => load s .rsi (s.regs.rsp+72) 5
  | 17 => plus s .rdx s.regs.rdx (s.mem.readSize .q (s.regs.rdx+16)) 4
  | 18 => ((s.setFlags (Flags.sub .q s.regs.rdx 56 s.flags)).setReg .q .rdx (s.regs.rdx-56)).setRip (s.rip+4)
  | 19 => load s .rcx (s.regs.rsp+56) 5
  | 20 => load s .rax s.regs.rsi 3
  | 21 => shiftLeft s .rax s.regs.rax 32 4
  | 22 => plus s .rax s.regs.rax (s.mem.readSize .q s.regs.rcx) 3
  | 23 => store s (s.regs.rdx+16) s.regs.rax 4
  | 24 => load s .rax (s.regs.rsi+16) 4
  | 25 => store s (s.regs.rdx+24) s.regs.rax 4
  | 26 => store s s.regs.rsp 0 8
  | 27 => store s (s.regs.rsp+8) 48 9
  | 28 => store s (s.regs.rsp+16) 48 9
  | 29 => store s (s.regs.rsp+24) 0 9
  | 30 => store s (s.regs.rsp+32) 0 9
  | 31 => store s (s.regs.rsp+40) s.regs.rax 5
  | 32 => (s.setReg .q .rdi s.regs.rsp).setRip (s.rip+3)
  | 33 => plus s .rsi s.regs.rsi 24 4
  | 34 => plus s .rdx s.regs.rdx 32 4
  | 35 => callEffect (-94661) s
  | 36 => load s .rdi (s.regs.rsp+48) 5
  | 37 => load s .rsi (s.regs.rsp+56) 5
  | 38 => load s .rdx (s.regs.rsp+72) 5
  | 39 => store s (s.regs.rdx+8) 18446744073709551615 8
  | 40 => store s (s.regs.rdx+80) 18446744073709551615 8
  | 41 => store s (s.regs.rdx+88) 18446744073709551615 8
  | 42 => load s .rax (s.regs.rdi+920) 7
  | 43 => load s .rcx (s.regs.rdi+984) 7
  | 44 =>
    let v := s.regs.rax
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 45 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 50) else s.setRip (s.rip+2)
  | 46 =>
    let v := s.regs.rcx
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 47 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 45) else s.setRip (s.rip+2)
  | 48 => plus s .rcx s.regs.rcx (s.mem.readSize .q (s.regs.rsi+8)) 4
  | 49 => store s (s.regs.rdx+152) s.regs.rcx 7
  | 50 => load s .rax s.regs.rdx 3
  | 51 => plus s .rax s.regs.rax 1 4
  | 52 => shiftLeft s .rax s.regs.rax 32 4
  | 53 => shiftRight s .rax s.regs.rax 32 4
  | 54 => (s.setReg .q .rcx 2).setRip (s.rip+7)
  | 55 => shiftLeft s .rcx s.regs.rcx 32 4
  | 56 => plus s .rax s.regs.rax s.regs.rcx 3
  | 57 => store s s.regs.rdx s.regs.rax 3
  | 58 => s.setRip (s.rip + 2 + 27)
  | 59 => load s .rax (s.regs.rsi+16) 4
  | 60 => shiftLeft s .rax s.regs.rax 3 4
  | 61 => store s s.regs.rsp s.regs.rax 4
  | 62 => load s .rsi (s.regs.rsi+24) 4
  | 63 => plus s .rsi s.regs.rsi s.regs.rdi 3
  | 64 => (s.setReg .q .rdi s.regs.rsp).setRip (s.rip+3)
  | 65 => callEffect (-61468) s
  | 66 => zero s .rax 2
  | 67 => plus s .rsp s.regs.rsp 88 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 69).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 69).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 69).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 69).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 69).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 69).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 69).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 69).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 69).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 69).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 69).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 69).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 69).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 69).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 69).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 69).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 69).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 69).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 69).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 69).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 69).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 69).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 69).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 69).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 69).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 69).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 69).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 69).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 69).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 69).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 69).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 69).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 69).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 69).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 69).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 69).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 69).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 69).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 69).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 69).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 69).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 69).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 69).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 69).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 69).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 69).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 69).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 69).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 69).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 69).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 69).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 69).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 69).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 69).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 69).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 69).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 69).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 69).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 69).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 69).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 69).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 69).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 69).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 69).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 69).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 69).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 69).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 69).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 69).val = 68 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_peer_down_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.PeerDown.X86_64
