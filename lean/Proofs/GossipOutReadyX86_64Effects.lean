import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.GossipOutReadyX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.GossipOutReady.X86_64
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

def logicReg (s : Cpu) (d : GPR) (v : Val) :=
  ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q d v).setRip (s.rip+3)

def regular (i : Fin 53) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 120 s.flags)).setReg .q .rsp (p-120)).setRip (s.rip+4)
  | 1 => store s p s.regs.rdi 4
  | 2 => store s (p+8) s.regs.rsi 5
  | 3 => load s .rdx (s.regs.rsi+16) 4
  | 4 => store s (p+80) s.regs.rdx 5
  | 5 => plus s .rdx s.regs.rdx s.regs.rdi 3
  | 6 => load s .rcx (s.regs.rdx+72) 4
  | 7 => load s .r8 (s.regs.rsi+24) 4
  | 8 => logicReg s .rcx (s.regs.rcx ||| s.regs.r8)
  | 9 => store s (s.regs.rdx+72) s.regs.rcx 4
  | 10 => load s .rcx (s.regs.rsi+32) 4
  | 11 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 12 => branch s .e 10
  | 13 => (s.setReg .q .rsi (p+40)).setRip (s.rip+5)
  | 14 => callEffect 43941 s
  | 15 => load s .rsi (p+8) 5
  | 16 => load s .r8 (s.regs.rsi+8) 4
  | 17 => load s .rdx s.regs.rsi 3
  | 18 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 19 => if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+128) else s.setRip (s.rip+6)
  | 20 => store s (p+88) s.regs.rdx 5
  | 21 => load s .rdi p 4
  | 22 => plus s .rdi s.regs.rdi s.regs.rdx 3
  | 23 => plus s .rdx s.regs.rdx 456 7
  | 24 => ((s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8-1)).setRip (s.rip+4)
  | 25 => store s (p+16) s.regs.rdx 5
  | 26 => store s (p+24) s.regs.r8 5
  | 27 => load s .rcx (s.regs.rsi+16) 4
  | 28 => store s (p+80) s.regs.rcx 5
  | 29 => (s.setReg .d .rcx 1).setRip (s.rip+5)
  | 30 => store s (p+96) s.regs.rcx 5
  | 31 => load s .r9 s.regs.rdi 3
  | 32 => load s .r10 (s.regs.rdi+8) 4
  | 33 => (s.setReg .q .r11 s.regs.r10).setRip (s.rip+3)
  | 34 => shiftRight s .r11 s.regs.r11 2 4
  | 35 => logicReg s .r11 (s.regs.r11 &&& s.regs.rcx)
  | 36 => store s (p+104) s.regs.r11 5
  | 37 => (s.setReg .q .r11 s.regs.r10).setRip (s.rip+3)
  | 38 => shiftRight s .r11 s.regs.r11 3 4
  | 39 => logicReg s .r11 (s.regs.r11 &&& s.regs.rcx)
  | 40 => store s (p+112) s.regs.r11 5
  | 41 => logicReg s .r9 (s.regs.r9 &&& s.regs.r10)
  | 42 => branch s .e 14
  | 43 => load s .rdi p 4
  | 44 => (s.setReg .q .rsi (p+40)).setRip (s.rip+5)
  | 45 => callEffect (-3900) s
  | 46 => load s .rdx (p+16) 5
  | 47 => load s .r8 (p+24) 5
  | 48 => load s .rsi (p+8) 5
  | 49 => s.setRipChecked (s.rip+5+(-137))
  | 50 => zero s .rax 2
  | 51 => plus s .rsp p 120 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 53).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 53).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 53).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 53).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 53).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 53).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 53).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 53).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 53).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 53).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 53).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 53).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 53).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 53).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 53).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 53).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 53).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 53).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 53).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 53).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 53).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 53).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 53).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 53).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 53).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 53).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 53).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 53).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 53).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 53).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 53).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 53).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 53).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 53).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 53).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 53).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 53).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 53).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 53).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 53).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 53).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 53).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 53).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 53).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 53).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 53).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 53).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 53).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 53).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 53).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 53).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 53).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 53).val = 52 := rfl

def jump137 (s : Cpu) := s.setRipChecked (s.rip+5+(-137))
def effect (i : Fin 53) (s : Cpu) := if i.val = 49 then jump137 s else regular i s

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_gossip_out_ready_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,regular,logicReg, shiftRight, shiftLeft, cmp, zero, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.GossipOutReady.X86_64
