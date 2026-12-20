import Proofs.BehaviourPenaltyX86_64Steps
import Proofs.ShellClockX86_64LinuxEffect
import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.PeerScoreX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.PeerScore.X86_64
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

open BehaviourPenalty.X86_64 (Masked masked_simd)

def compareLow (s : Cpu) (l r : XmmReg) :=
  let a := (s.getXmm l).setWidth 64
  let b := (s.getXmm r).setWidth 64
  let f := SoftFloat.preFlags SoftFloat.binary64 false a b
  (({s with mxcsr := s.mxcsr ||| f} : Cpu).setFlags
    (Flags.fcmpFlags (SoftFloat.fcmp SoftFloat.binary64 a b) s.flags)).setRip (s.rip+4)

def takeMin (s : Cpu) (r : XmmReg) :=
  let b := (s.getXmm r).setWidth 64
  let f := vminmaxFlags .q (s.getXmm .x0) b
  (({s with mxcsr := s.mxcsr ||| f} : Cpu).setXmm .x0
    (vminmaxLow false .q (s.getXmm .x0) b)).setRip (s.rip+4)

def arith (s : Cpu) (op : VArithOp) (l r : XmmReg) :=
  let v := varithLow op .q (mxcsrRC s.mxcsr) (s.getXmm l) ((s.getXmm r).setWidth 64)
  (({s with mxcsr := s.mxcsr ||| v.2} : Cpu).setXmm l v.1).setRip (s.rip+4)

def toFloat (s : Cpu) (dst : XmmReg) :=
  let v := cvtsi2Low true true (mxcsrRC s.mxcsr) (s.getXmm dst) (s.getReg .q .rax)
  (({s with mxcsr := s.mxcsr ||| v.2} : Cpu).setXmm dst v.1).setRip (s.rip+5)

def effect (i : Fin 182) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => (s.push .q s.regs.rbx).setRip (s.rip+1)
  | 1 => (s.push .q s.regs.rbp).setRip (s.rip+1)
  | 2 => (s.push .q s.regs.r12).setRip (s.rip+2)
  | 3 => (s.push .q s.regs.r13).setRip (s.rip+2)
  | 4 => (s.push .q s.regs.r14).setRip (s.rip+2)
  | 5 => (s.push .q s.regs.r15).setRip (s.rip+2)
  | 6 => ((s.setFlags (Flags.sub .q s.regs.rsp 104 s.flags)).setReg .q .rsp (s.regs.rsp-104)).setRip (s.rip+4)
  | 7 => (s.setReg .q .r15 s.regs.rdi).setRip (s.rip+3)
  | 8 => (s.setReg .q .rbx s.regs.rsi).setRip (s.rip+3)
  | 9 => (s.setReg .q .r14 s.regs.rcx).setRip (s.rip+3)
  | 10 => load s .rax s.regs.rdx 3
  | 11 => store s s.regs.rsp s.regs.rax 4
  | 12 => (s.setReg .q .rdi s.regs.rsi).setRip (s.rip+3)
  | 13 => (s.setXmm .x0 0).setRip (s.rip+4)
  | 14 => store s (s.regs.rsp+32) ((s.getXmm .x0).setWidth 64) 6
  | 15 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.r15+920)) 0 s.flags)).setRip (s.rip+8)
  | 16 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 676) else s.setRip (s.rip+6)
  | 17 => ((s.setFlags (Flags.sub .q s.regs.rdi s.regs.r15 s.flags)).setReg .q .rdi (s.regs.rdi-s.regs.r15)).setRip (s.rip+3)
  | 18 => store s (s.regs.rsp+48) s.regs.rdi 5
  | 19 => (s.setReg .q .rdi s.regs.r15).setRip (s.rip+3)
  | 20 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 21 => (s.setReg .q .rdx (s.regs.rsp+56)).setRip (s.rip+5)
  | 22 => callEffect (-29475) s
  | 23 => load s .rax (s.regs.rsp+56) 5
  | 24 => (s.setReg .q .rbp s.regs.rax).setRip (s.rip+3)
  | 25 => zero s .r12 3
  | 26 => load s .r13 (s.regs.r15+1352) 7
  | 27 => (s.setFlags (Flags.sub .q s.regs.r12 s.regs.r13 s.flags)).setRip (s.rip+3)
  | 28 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 418) else s.setRip (s.rip+6)
  | 29 => (s.setReg .q .rdi s.regs.r12).setRip (s.rip+3)
  | 30 => store s (s.regs.rsp+64) s.regs.rdi 5
  | 31 => store s (s.regs.rsp+80) s.regs.rsi 5
  | 32 => store s (s.regs.rsp+88) s.regs.rdx 5
  | 33 => (s.setReg .q .rdi s.regs.r15).setRip (s.rip+3)
  | 34 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 35 => (s.setReg .q .rdx (s.regs.rsp+72)).setRip (s.rip+5)
  | 36 => callEffect (-210) s
  | 37 => load s .rax (s.regs.rsp+72) 5
  | 38 => load s .rdi (s.regs.rsp+64) 5
  | 39 => load s .rsi (s.regs.rsp+80) 5
  | 40 => load s .rdx (s.regs.rsp+88) 5
  | 41 =>
    let v := s.regs.rax &&& s.regs.rax
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 42 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 345) else s.setRip (s.rip+6)
  | 43 => plus s .rax s.regs.rax s.regs.r15 3
  | 44 => store s (s.regs.rsp+8) s.regs.rax 5
  | 45 => (s.setReg .q .rdi s.regs.rbp).setRip (s.rip+3)
  | 46 => (s.setReg .q .rsi s.regs.r12).setRip (s.rip+3)
  | 47 => store s (s.regs.rsp+64) s.regs.rdi 5
  | 48 => store s (s.regs.rsp+72) s.regs.rsi 5
  | 49 => store s (s.regs.rsp+88) s.regs.rdx 5
  | 50 => (s.setReg .q .rdi s.regs.r15).setRip (s.rip+3)
  | 51 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 52 => (s.setReg .q .rdx (s.regs.rsp+80)).setRip (s.rip+5)
  | 53 => callEffect (-29486) s
  | 54 => load s .rax (s.regs.rsp+80) 5
  | 55 => load s .rdi (s.regs.rsp+64) 5
  | 56 => load s .rsi (s.regs.rsp+72) 5
  | 57 => load s .rdx (s.regs.rsp+88) 5
  | 58 => plus s .rax s.regs.rax s.regs.r15 3
  | 59 => store s (s.regs.rsp+16) s.regs.rax 5
  | 60 => load s .r11 (s.regs.rsp+8) 5
  | 61 => load s .r10 (s.regs.rsp+16) 5
  | 62 => (s.setXmm .x2 0).setRip (s.rip+4)
  | 63 =>
    let v := (s.mem.readSize .q s.regs.r10) &&& 2
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+7)
  | 64 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 154) else s.setRip (s.rip+6)
  | 65 => load s .r8 s.regs.rsp 4
  | 66 => ((s.setFlags (Flags.sub .q s.regs.r8 (s.mem.readSize .q (s.regs.r10+8)) s.flags)).setReg .q .r8 (s.regs.r8-(s.mem.readSize .q (s.regs.r10+8)))).setRip (s.rip+4)
  | 67 => load s .r9 (s.regs.r11+16) 4
  | 68 =>
    let v := s.regs.r9 &&& s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 69 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 6) else s.setRip (s.rip+2)
  | 70 => (s.setReg .d .r9 1).setRip (s.rip+6)
  | 71 => (s.setReg .q .rax s.regs.r8).setRip (s.rip+3)
  | 72 => zero s .rdx 2
  | 73 => ShellClock.X86_64.Linux.divStep s s.regs.r9 (s.rip+3)
  | 74 =>
    let v := s.regs.rax &&& s.regs.rax
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 75 => if Cc.ns.eval s.flags then s.setRip (s.rip + 2 + 23) else s.setRip (s.rip+2)
  | 76 => (s.setReg .q .rcx s.regs.rax).setRip (s.rip+3)
  | 77 => BehaviourPenalty.X86_64.keepLowBit s
  | 78 => BehaviourPenalty.X86_64.shiftHalf s
  | 79 => BehaviourPenalty.X86_64.jamLowBit s
  | 80 => toFloat s .x0
  | 81 => arith s .add .x0 .x0
  | 82 => s.setRip (s.rip + 2 + 5)
  | 83 => toFloat s .x0
  | 84 => (s.setXmm .x1 ((s.mem.readSize .q (s.regs.r11+24)).setWidth 128)).setRip (s.rip+6)
  | 85 => compareLow s .x0 .x1
  | 86 => if Cc.p.eval s.flags then s.setRip (s.rip + 2 + 8) else s.setRip (s.rip+2)
  | 87 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 12) else s.setRip (s.rip+2)
  | 88 => (s.setXmm .x0 (s.getXmm .x0 ||| s.getXmm .x1)).setRip (s.rip+4)
  | 89 => s.setRip (s.rip + 2 + 10)
  | 90 => arith s .add .x0 .x1
  | 91 => s.setRip (s.rip + 2 + 4)
  | 92 => takeMin s .x1
  | 93 => (s.setXmm .x4 ((s.mem.readSize .q (s.regs.r11+8)).setWidth 128)).setRip (s.rip+6)
  | 94 => arith s .mul .x0 .x4
  | 95 => arith s .add .x2 .x0
  | 96 => (s.setFlags (Flags.sub .q s.regs.r8 (s.mem.readSize .q (s.regs.r11+88)) s.flags)).setRip (s.rip+4)
  | 97 => if Cc.be.eval s.flags then s.setRip (s.rip + 2 + 40) else s.setRip (s.rip+2)
  | 98 => (s.setXmm .x0 ((s.mem.readSize .q (s.regs.r10+32)).setWidth 128)).setRip (s.rip+6)
  | 99 => (s.setXmm .x1 ((s.mem.readSize .q (s.regs.r11+72)).setWidth 128)).setRip (s.rip+6)
  | 100 => compareLow s .x1 .x0
  | 101 => if Cc.be.eval s.flags then s.setRip (s.rip + 2 + 22) else s.setRip (s.rip+2)
  | 102 => arith s .sub .x1 .x0
  | 103 => arith s .mul .x1 .x1
  | 104 => (s.setXmm .x4 ((s.mem.readSize .q (s.regs.r11+56)).setWidth 128)).setRip (s.rip+6)
  | 105 => arith s .mul .x1 .x4
  | 106 => arith s .add .x2 .x1
  | 107 => (s.setXmm .x0 ((s.mem.readSize .q (s.regs.r10+24)).setWidth 128)).setRip (s.rip+6)
  | 108 => (s.setXmm .x4 ((s.mem.readSize .q (s.regs.r11+32)).setWidth 128)).setRip (s.rip+6)
  | 109 => arith s .mul .x0 .x4
  | 110 => arith s .add .x2 .x0
  | 111 => (s.setXmm .x0 ((s.mem.readSize .q (s.regs.r10+40)).setWidth 128)).setRip (s.rip+6)
  | 112 => (s.setXmm .x4 ((s.mem.readSize .q (s.regs.r11+104)).setWidth 128)).setRip (s.rip+6)
  | 113 => arith s .mul .x0 .x4
  | 114 => arith s .add .x2 .x0
  | 115 => (s.setXmm .x0 ((s.mem.readSize .q (s.regs.r10+48)).setWidth 128)).setRip (s.rip+6)
  | 116 => arith s .mul .x0 .x0
  | 117 => (s.setXmm .x4 ((s.mem.readSize .q (s.regs.r11+120)).setWidth 128)).setRip (s.rip+6)
  | 118 => arith s .mul .x0 .x4
  | 119 => arith s .add .x2 .x0
  | 120 => (s.setXmm .x4 ((s.mem.readSize .q s.regs.r11).setWidth 128)).setRip (s.rip+5)
  | 121 => arith s .mul .x2 .x4
  | 122 => (s.setXmm .x0 ((s.mem.readSize .q (s.regs.rsp+32)).setWidth 128)).setRip (s.rip+6)
  | 123 => arith s .add .x0 .x2
  | 124 => store s (s.regs.rsp+32) ((s.getXmm .x0).setWidth 64) 6
  | 125 => ((s.setFlags (Flags.inc .q s.regs.r12 s.flags)).setReg .q .r12 (s.regs.r12+1)).setRip (s.rip+3)
  | 126 => s.setRip (s.rip + 5 + (-427))
  | 127 => (s.setXmm .x0 ((s.mem.readSize .q (s.regs.rsp+32)).setWidth 128)).setRip (s.rip+6)
  | 128 => (s.setXmm .x1 ((s.mem.readSize .q (s.regs.r15+1040)).setWidth 128)).setRip (s.rip+9)
  | 129 => (s.setXmm .x2 0).setRip (s.rip+4)
  | 130 => compareLow s .x1 .x2
  | 131 => if Cc.be.eval s.flags then s.setRip (s.rip + 2 + 33) else s.setRip (s.rip+2)
  | 132 => (s.setXmm .x3 ((s.mem.readSize .q (s.regs.r15+1040)).setWidth 128)).setRip (s.rip+9)
  | 133 => compareLow s .x0 .x3
  | 134 => if Cc.p.eval s.flags then s.setRip (s.rip + 2 + 8) else s.setRip (s.rip+2)
  | 135 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 12) else s.setRip (s.rip+2)
  | 136 => (s.setXmm .x0 (s.getXmm .x0 ||| s.getXmm .x3)).setRip (s.rip+4)
  | 137 => s.setRip (s.rip + 2 + 10)
  | 138 => arith s .add .x0 .x3
  | 139 => s.setRip (s.rip + 2 + 4)
  | 140 => takeMin s .x3
  | 141 => (s.setXmm .x1 ((s.mem.readSize .q (s.regs.rbx+120)).setWidth 128)).setRip (s.rip+5)
  | 142 => (s.setXmm .x4 ((s.mem.readSize .q (s.regs.r15+992)).setWidth 128)).setRip (s.rip+9)
  | 143 => arith s .mul .x1 .x4
  | 144 => arith s .add .x0 .x1
  | 145 => store s (s.regs.rsp+32) ((s.getXmm .x0).setWidth 64) 6
  | 146 => (s.setReg .q .rdi s.regs.r15).setRip (s.rip+3)
  | 147 => (s.setReg .q .rsi (s.regs.rbx+96)).setRip (s.rip+4)
  | 148 => (s.setReg .q .rdx (s.regs.rsp+40)).setRip (s.rip+5)
  | 149 => callEffect 137 s
  | 150 => load s .rax (s.regs.rsp+40) 5
  | 151 => (s.setXmm .x0 ((s.mem.readSize .q (s.regs.rsp+32)).setWidth 128)).setRip (s.rip+6)
  | 152 => load s .rcx (s.regs.r15+1008) 7
  | 153 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.rcx s.flags)).setRip (s.rip+3)
  | 154 => if Cc.be.eval s.flags then s.setRip (s.rip + 2 + 29) else s.setRip (s.rip+2)
  | 155 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.rcx s.flags)).setReg .q .rax (s.regs.rax-s.regs.rcx)).setRip (s.rip+3)
  | 156 => toFloat s .x1
  | 157 => arith s .mul .x1 .x1
  | 158 => (s.setXmm .x4 ((s.mem.readSize .q (s.regs.r15+1000)).setWidth 128)).setRip (s.rip+9)
  | 159 => arith s .mul .x1 .x4
  | 160 => arith s .add .x0 .x1
  | 161 => (s.setXmm .x1 ((s.mem.readSize .q (s.regs.rbx+128)).setWidth 128)).setRip (s.rip+8)
  | 162 => (s.setXmm .x2 ((s.mem.readSize .q (s.regs.r15+1024)).setWidth 128)).setRip (s.rip+9)
  | 163 => compareLow s .x1 .x2
  | 164 => if Cc.be.eval s.flags then s.setRip (s.rip + 2 + 31) else s.setRip (s.rip+2)
  | 165 => arith s .sub .x1 .x2
  | 166 => arith s .mul .x1 .x1
  | 167 => (s.setXmm .x4 ((s.mem.readSize .q (s.regs.r15+1016)).setWidth 128)).setRip (s.rip+9)
  | 168 => arith s .mul .x1 .x4
  | 169 => arith s .add .x0 .x1
  | 170 => s.setRip (s.rip + 2 + 4)
  | 171 => (s.setXmm .x0 0).setRip (s.rip+4)
  | 172 => store s s.regs.r14 ((s.getXmm .x0).setWidth 64) 5
  | 173 => zero s .rax 2
  | 174 => plus s .rsp s.regs.rsp 104 4
  | 175 => ((s.setReg .q .rsp (p+8)).setReg .q .r15 (s.mem.readSize .q p)).setRip (s.rip+2)
  | 176 => ((s.setReg .q .rsp (p+8)).setReg .q .r14 (s.mem.readSize .q p)).setRip (s.rip+2)
  | 177 => ((s.setReg .q .rsp (p+8)).setReg .q .r13 (s.mem.readSize .q p)).setRip (s.rip+2)
  | 178 => ((s.setReg .q .rsp (p+8)).setReg .q .r12 (s.mem.readSize .q p)).setRip (s.rip+2)
  | 179 => ((s.setReg .q .rsp (p+8)).setReg .q .rbp (s.mem.readSize .q p)).setRip (s.rip+1)
  | 180 => ((s.setReg .q .rsp (p+8)).setReg .q .rbx (s.mem.readSize .q p)).setRip (s.rip+1)
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 182).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 182).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 182).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 182).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 182).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 182).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 182).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 182).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 182).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 182).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 182).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 182).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 182).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 182).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 182).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 182).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 182).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 182).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 182).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 182).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 182).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 182).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 182).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 182).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 182).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 182).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 182).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 182).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 182).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 182).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 182).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 182).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 182).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 182).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 182).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 182).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 182).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 182).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 182).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 182).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 182).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 182).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 182).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 182).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 182).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 182).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 182).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 182).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 182).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 182).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 182).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 182).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 182).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 182).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 182).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 182).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 182).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 182).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 182).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 182).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 182).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 182).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 182).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 182).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 182).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 182).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 182).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 182).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 182).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 182).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 182).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 182).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 182).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 182).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 182).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 182).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 182).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 182).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 182).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 182).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 182).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 182).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 182).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 182).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 182).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 182).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 182).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 182).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 182).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 182).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 182).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 182).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 182).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 182).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 182).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 182).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 182).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 182).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 182).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 182).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 182).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 182).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 182).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 182).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 182).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 182).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 182).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 182).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 182).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 182).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 182).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 182).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 182).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 182).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 182).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 182).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 182).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 182).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 182).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 182).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 182).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 182).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 182).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 182).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 182).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 182).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 182).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 182).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 182).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 182).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 182).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 182).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 182).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 182).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 182).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 182).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 182).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 182).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 182).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 182).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 182).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 182).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 182).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 182).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 182).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 182).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 182).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 182).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 182).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 182).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 182).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 182).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 182).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 182).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 182).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 182).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 182).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 182).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 182).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 182).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 182).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 182).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 182).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 182).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 182).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 182).val = 165 := rfl
@[simp] theorem fin166 : (166 : Fin 182).val = 166 := rfl
@[simp] theorem fin167 : (167 : Fin 182).val = 167 := rfl
@[simp] theorem fin168 : (168 : Fin 182).val = 168 := rfl
@[simp] theorem fin169 : (169 : Fin 182).val = 169 := rfl
@[simp] theorem fin170 : (170 : Fin 182).val = 170 := rfl
@[simp] theorem fin171 : (171 : Fin 182).val = 171 := rfl
@[simp] theorem fin172 : (172 : Fin 182).val = 172 := rfl
@[simp] theorem fin173 : (173 : Fin 182).val = 173 := rfl
@[simp] theorem fin174 : (174 : Fin 182).val = 174 := rfl
@[simp] theorem fin175 : (175 : Fin 182).val = 175 := rfl
@[simp] theorem fin176 : (176 : Fin 182).val = 176 := rfl
@[simp] theorem fin177 : (177 : Fin 182).val = 177 := rfl
@[simp] theorem fin178 : (178 : Fin 182).val = 178 := rfl
@[simp] theorem fin179 : (179 : Fin 182).val = 179 := rfl
@[simp] theorem fin180 : (180 : Fin 182).val = 180 := rfl
@[simp] theorem fin181 : (181 : Fin 182).val = 181 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_score_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.PeerScore.X86_64
