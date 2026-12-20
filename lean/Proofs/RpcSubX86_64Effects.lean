import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.RpcSubX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcSub.X86_64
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

def effect (i : Fin 239) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 648 s.flags)).setReg .q .rsp (s.regs.rsp-648)).setRip (s.rip+7)
  | 1 => store s (s.regs.rsp+16) s.regs.rdi 5
  | 2 => store s (s.regs.rsp+24) s.regs.rsi 5
  | 3 => store s (s.regs.rsp+32) s.regs.rdx 5
  | 4 => store s (s.regs.rsp+40) s.regs.rcx 5
  | 5 => load s .r9 s.regs.rsi 3
  | 6 => load s .r8 (s.regs.rdi+1328) 7
  | 7 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 8 => (s.setReg .q .r10 s.regs.r9).setRip (s.rip+3)
  | 9 => (s.setReg .q .r11 184).setRip (s.rip+7)
  | 10 => ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r11 4
  | 11 => plus s .r8 s.regs.r8 s.regs.r10 3
  | 12 => load s .r10 s.regs.r8 3
  | 13 => shiftLeft s .r10 s.regs.r10 32 4
  | 14 =>
    let v := s.regs.r10 ||| s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+3)
  | 15 => store s (s.regs.rsp+48) s.regs.r10 5
  | 16 => load s .r8 (s.regs.rsi+8) 4
  | 17 => store s (s.regs.rsp+56) s.regs.r8 5
  | 18 => load s .r9 (s.regs.rsi+16) 4
  | 19 => store s (s.regs.rsp+64) s.regs.r9 5
  | 20 => (s.setReg .q .r10 0).setRip (s.rip+7)
  | 21 => store s (s.regs.rsp+72) s.regs.r10 5
  | 22 => store s (s.regs.rsp+80) s.regs.r10 5
  | 23 => store s (s.regs.rsp+120) s.regs.r10 5
  | 24 => store s (s.regs.rsp+128) s.regs.r10 8
  | 25 => load s .rdi (s.regs.rsp+16) 5
  | 26 => load s .r8 (s.regs.rsp+56) 5
  | 27 => plus s .rdi s.regs.rdi s.regs.r8 3
  | 28 =>
    let v := s.regs.rdi &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rdi v).setRip (s.rip+4)
  | 29 =>
    let v := s.regs.r8 &&& 7
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r8 v).setRip (s.rip+4)
  | 30 => store s (s.regs.rsp+144) s.regs.r8 8
  | 31 => load s .r9 (s.regs.rsp+64) 5
  | 32 => store s (s.regs.rsp+152) s.regs.r9 8
  | 33 => (s.setReg .q .rsi (s.regs.rsp+144)).setRip (s.rip+8)
  | 34 => callEffect (-32991) s
  | 35 => load s .r8 (s.regs.rsp+144) 8
  | 36 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 37 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 214) else s.setRip (s.rip+6)
  | 38 => (s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setRip (s.rip+4)
  | 39 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 943) else s.setRip (s.rip+6)
  | 40 => load s .r8 (s.regs.rsp+56) 5
  | 41 => load s .r9 (s.regs.rsp+64) 5
  | 42 => load s .r10 (s.regs.rsp+184) 8
  | 43 => ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.r10 s.flags)).setReg .q .r9 (s.regs.r9-s.regs.r10)).setRip (s.rip+3)
  | 44 => store s (s.regs.rsp+64) s.regs.r9 5
  | 45 => plus s .r10 s.regs.r10 s.regs.r8 3
  | 46 => store s (s.regs.rsp+56) s.regs.r10 5
  | 47 => load s .r9 (s.regs.rsp+152) 8
  | 48 => load s .r10 (s.regs.rsp+160) 8
  | 49 => load s .r11 (s.regs.rsp+168) 8
  | 50 => (s.setFlags (Flags.sub .q s.regs.r9 2 s.flags)).setRip (s.rip+4)
  | 51 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 39) else s.setRip (s.rip+2)
  | 52 => (s.setFlags (Flags.sub .q s.regs.r10 2 s.flags)).setRip (s.rip+4)
  | 53 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + (-157)) else s.setRip (s.rip+6)
  | 54 => plus s .r8 s.regs.r8 s.regs.r11 3
  | 55 => store s (s.regs.rsp+120) s.regs.r8 5
  | 56 => load s .r11 (s.regs.rsp+176) 8
  | 57 => store s (s.regs.rsp+128) s.regs.r11 8
  | 58 => s.setRip (s.rip + 5 + (-186))
  | 59 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 60 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + (-196)) else s.setRip (s.rip+6)
  | 61 => (s.setFlags (Flags.sub .q s.regs.r9 1 s.flags)).setRip (s.rip+4)
  | 62 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 23) else s.setRip (s.rip+2)
  | 63 => (s.setFlags (Flags.sub .q s.regs.r11 0 s.flags)).setRip (s.rip+4)
  | 64 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 7) else s.setRip (s.rip+2)
  | 65 => (s.setReg .q .r11 1).setRip (s.rip+7)
  | 66 => store s (s.regs.rsp+72) s.regs.r11 5
  | 67 => s.setRip (s.rip + 5 + (-225))
  | 68 => (s.setFlags (Flags.sub .q s.regs.r11 0 s.flags)).setRip (s.rip+4)
  | 69 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + (-235)) else s.setRip (s.rip+6)
  | 70 => (s.setFlags (Flags.sub .q s.regs.r9 3 s.flags)).setRip (s.rip+4)
  | 71 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 17) else s.setRip (s.rip+2)
  | 72 => (s.setReg .q .r11 24).setRip (s.rip+7)
  | 73 => store s (s.regs.rsp+80) s.regs.r11 5
  | 74 => s.setRip (s.rip + 5 + (-258))
  | 75 => (s.setFlags (Flags.sub .q s.regs.r9 4 s.flags)).setRip (s.rip+4)
  | 76 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + (-268)) else s.setRip (s.rip+6)
  | 77 => load s .r11 (s.regs.rsp+80) 5
  | 78 =>
    let v := s.regs.r11 ||| 16
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+4)
  | 79 => store s (s.regs.rsp+80) s.regs.r11 5
  | 80 => s.setRip (s.rip + 5 + (-287))
  | 81 => load s .r10 (s.regs.rsp+128) 8
  | 82 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 83 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 721) else s.setRip (s.rip+6)
  | 84 => (s.setFlags (Flags.sub .q s.regs.r10 257 s.flags)).setRip (s.rip+7)
  | 85 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 708) else s.setRip (s.rip+6)
  | 86 => load s .r8 (s.regs.rsp+16) 5
  | 87 => load s .r9 (s.regs.rsp+120) 5
  | 88 => plus s .r8 s.regs.r8 s.regs.r9 3
  | 89 => (s.setReg .q .r9 (s.regs.rsp+208)).setRip (s.rip+8)
  | 90 => store s (s.regs.rsp+192) s.regs.r10 8
  | 91 => (s.setReg .q .r11 (Value.zext .b (s.mem.readSize .b s.regs.r8))).setRip (s.rip+4)
  | 92 => ({s with mem := s.mem.writeSize .b s.regs.r9 (Value.trunc .b s.regs.r11)} : Cpu).setRip (s.rip+3)
  | 93 => plus s .r8 s.regs.r8 1 4
  | 94 => plus s .r9 s.regs.r9 1 4
  | 95 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 96 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 97 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + (-25)) else s.setRip (s.rip+2)
  | 98 => (s.setReg .q .rdi (s.regs.rsp+208)).setRip (s.rip+8)
  | 99 => (s.setReg .q .rsi (s.regs.rsp+192)).setRip (s.rip+8)
  | 100 => (s.setReg .q .rdx (s.regs.rsp+200)).setRip (s.rip+8)
  | 101 => callEffect (-119625) s
  | 102 => load s .rdi (s.regs.rsp+16) 5
  | 103 => (s.setReg .q .rsi (s.regs.rsp+192)).setRip (s.rip+8)
  | 104 => (s.setReg .q .rdx (s.regs.rsp+464)).setRip (s.rip+8)
  | 105 => callEffect (-71555) s
  | 106 => load s .r8 (s.regs.rsp+464) 8
  | 107 => (s.setFlags (Flags.sub .q s.regs.r8 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 108 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 80) else s.setRip (s.rip+2)
  | 109 => load s .r10 (s.regs.rsp+72) 5
  | 110 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 111 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 570) else s.setRip (s.rip+6)
  | 112 => load s .rdi (s.regs.rsp+16) 5
  | 113 => load s .r9 (s.regs.rdi+1344) 7
  | 114 => plus s .r9 s.regs.r9 s.regs.rdi 3
  | 115 => load s .r10 (s.regs.rdi+1352) 7
  | 116 => (s.setReg .q .r8 0).setRip (s.rip+7)
  | 117 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 118 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 531) else s.setRip (s.rip+6)
  | 119 => load s .r11 s.regs.r9 3
  | 120 => (s.setFlags (Flags.sub .q s.regs.r11 0 s.flags)).setRip (s.rip+4)
  | 121 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 17) else s.setRip (s.rip+2)
  | 122 => plus s .r9 s.regs.r9 456 7
  | 123 => plus s .r8 s.regs.r8 1 4
  | 124 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 125 => s.setRip (s.rip + 2 + (-36))
  | 126 => load s .rdi (s.regs.rsp+16) 5
  | 127 => load s .rsi (s.regs.rsp+24) 5
  | 128 => load s .r9 s.regs.rsi 3
  | 129 => load s .r10 (s.regs.rdi+1352) 7
  | 130 => ShellSize.X86_64.multiplied s .r9 s.regs.r9 s.regs.r10 4
  | 131 => plus s .r9 s.regs.r9 s.regs.r8 3
  | 132 => shiftLeft s .r9 s.regs.r9 6 4
  | 133 => load s .r10 (s.regs.rdi+1360) 7
  | 134 => plus s .r9 s.regs.r9 s.regs.r10 3
  | 135 => plus s .r9 s.regs.r9 s.regs.rdi 3
  | 136 => store s (s.regs.rsp+96) s.regs.r9 5
  | 137 => (s.setReg .q .r11 456).setRip (s.rip+7)
  | 138 => ShellSize.X86_64.multiplied s .r8 s.regs.r8 s.regs.r11 4
  | 139 => load s .r10 (s.regs.rdi+1344) 7
  | 140 => plus s .r8 s.regs.r8 s.regs.r10 3
  | 141 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 142 => store s (s.regs.rsp+104) s.regs.r8 5
  | 143 => load s .r10 s.regs.r9 3
  | 144 =>
    let v := s.regs.r10 &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)
  | 145 => load s .r11 (s.regs.rsp+72) 5
  | 146 => (s.setFlags (Flags.sub .q s.regs.r10 s.regs.r11 s.flags)).setRip (s.rip+3)
  | 147 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 15) else s.setRip (s.rip+2)
  | 148 => (s.setFlags (Flags.sub .q s.regs.r11 0 s.flags)).setRip (s.rip+4)
  | 149 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 400) else s.setRip (s.rip+6)
  | 150 => s.setRip (s.rip + 5 + 223)
  | 151 => store s (s.regs.rsp+56) s.regs.r11 5
  | 152 => load s .rdi (s.regs.rsp+32) 5
  | 153 => (s.setReg .q .rsi (s.regs.rsp+176)).setRip (s.rip+8)
  | 154 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 155 => callEffect (-61099) s
  | 156 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 157 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 364) else s.setRip (s.rip+6)
  | 158 => load s .r10 (s.regs.rsp+72) 5
  | 159 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 160 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 202) else s.setRip (s.rip+6)
  | 161 => load s .r10 (s.regs.rsp+464) 8
  | 162 => (s.setFlags (Flags.sub .q s.regs.r10 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 163 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 129) else s.setRip (s.rip+6)
  | 164 => load s .r8 (s.regs.rsp+104) 5
  | 165 => (s.setReg .q .r11 1).setRip (s.rip+7)
  | 166 => store s s.regs.r8 s.regs.r11 3
  | 167 => (s.setReg .q .r11 0).setRip (s.rip+7)
  | 168 => store s (s.regs.r8+8) s.regs.r11 4
  | 169 => load s .r10 (s.regs.rsp+128) 8
  | 170 => store s (s.regs.r8+16) s.regs.r10 4
  | 171 => load s .r10 (s.regs.rsp+200) 8
  | 172 => store s (s.regs.r8+24) s.regs.r10 4
  | 173 => (s.setReg .q .r9 s.regs.r8).setRip (s.rip+3)
  | 174 => plus s .r9 s.regs.r9 32 4
  | 175 => (s.setReg .q .r10 53).setRip (s.rip+7)
  | 176 => store s s.regs.r9 s.regs.r11 3
  | 177 => plus s .r9 s.regs.r9 8 4
  | 178 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 179 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 180 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + (-17)) else s.setRip (s.rip+2)
  | 181 => (s.setReg .q .r9 s.regs.r8).setRip (s.rip+3)
  | 182 => plus s .r9 s.regs.r9 32 4
  | 183 => (s.setReg .q .r8 (s.regs.rsp+208)).setRip (s.rip+8)
  | 184 => load s .r10 (s.regs.rsp+128) 8
  | 185 => (s.setReg .q .r11 (Value.zext .b (s.mem.readSize .b s.regs.r8))).setRip (s.rip+4)
  | 186 => ({s with mem := s.mem.writeSize .b s.regs.r9 (Value.trunc .b s.regs.r11)} : Cpu).setRip (s.rip+3)
  | 187 => plus s .r8 s.regs.r8 1 4
  | 188 => plus s .r9 s.regs.r9 1 4
  | 189 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 190 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 191 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + (-25)) else s.setRip (s.rip+2)
  | 192 => load s .r8 (s.regs.rsp+104) 5
  | 193 => load s .r9 (s.regs.r8+312) 7
  | 194 => plus s .r9 s.regs.r9 1 4
  | 195 => store s (s.regs.r8+312) s.regs.r9 7
  | 196 => load s .r9 (s.regs.rsp+96) 5
  | 197 => load s .r10 s.regs.r9 3
  | 198 =>
    let v := s.regs.r10 &&& 18446744073709551591
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)
  | 199 => load s .r11 (s.regs.rsp+80) 5
  | 200 =>
    let v := s.regs.r10 ||| s.regs.r11
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+3)
  | 201 =>
    let v := s.regs.r10 ||| 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)
  | 202 => store s s.regs.r9 s.regs.r10 3
  | 203 => s.setRip (s.rip + 5 + 140)
  | 204 => load s .rdi (s.regs.rsp+96) 5
  | 205 => load s .r10 s.regs.rdi 3
  | 206 =>
    let v := s.regs.r10 &&& 2
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)
  | 207 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 208 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 27) else s.setRip (s.rip+2)
  | 209 => load s .rsi (s.regs.rsp+104) 5
  | 210 => load s .rdx (s.regs.rsp+40) 5
  | 211 => load s .rcx (s.regs.rsp+16) 5
  | 212 => plus s .rcx s.regs.rcx 920 7
  | 213 => callEffect (-54203) s
  | 214 => load s .rdi (s.regs.rsp+96) 5
  | 215 => load s .rsi (s.regs.rsp+104) 5
  | 216 => load s .r8 s.regs.rdi 3
  | 217 => (s.setReg .q .r9 s.regs.r8).setRip (s.rip+3)
  | 218 => shiftRight s .r9 s.regs.r9 2 4
  | 219 =>
    let v := s.regs.r9 &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 220 => load s .r10 (s.regs.rsi+296) 7
  | 221 => ((s.setFlags (Flags.sub .q s.regs.r10 s.regs.r9 s.flags)).setReg .q .r10 (s.regs.r10-s.regs.r9)).setRip (s.rip+3)
  | 222 => store s (s.regs.rsi+296) s.regs.r10 7
  | 223 =>
    let v := s.regs.r8 &&& 18446744073709551584
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r8 v).setRip (s.rip+4)
  | 224 => store s s.regs.rdi s.regs.r8 3
  | 225 => load s .r9 (s.regs.rsi+312) 7
  | 226 => ((s.setFlags (Flags.sub .q s.regs.r9 1 s.flags)).setReg .q .r9 (s.regs.r9-1)).setRip (s.rip+4)
  | 227 => store s (s.regs.rsi+312) s.regs.r9 7
  | 228 => load s .r8 (s.regs.rsi+8) 4
  | 229 => load s .r11 (s.regs.rsi+288) 7
  | 230 =>
    let v := s.regs.r8 ||| s.regs.r11
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r8 v).setRip (s.rip+3)
  | 231 =>
    let v := s.regs.r8 ||| s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r8 v).setRip (s.rip+3)
  | 232 =>
    let v := s.regs.r8 ||| s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r8 v).setRip (s.rip+3)
  | 233 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 234 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 3) else s.setRip (s.rip+2)
  | 235 => store s s.regs.rsi s.regs.r8 3
  | 236 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 237 => plus s .rsp s.regs.rsp 648 7
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 239).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 239).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 239).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 239).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 239).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 239).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 239).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 239).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 239).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 239).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 239).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 239).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 239).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 239).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 239).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 239).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 239).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 239).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 239).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 239).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 239).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 239).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 239).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 239).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 239).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 239).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 239).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 239).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 239).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 239).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 239).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 239).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 239).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 239).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 239).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 239).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 239).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 239).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 239).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 239).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 239).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 239).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 239).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 239).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 239).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 239).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 239).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 239).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 239).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 239).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 239).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 239).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 239).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 239).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 239).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 239).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 239).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 239).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 239).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 239).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 239).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 239).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 239).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 239).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 239).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 239).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 239).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 239).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 239).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 239).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 239).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 239).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 239).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 239).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 239).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 239).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 239).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 239).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 239).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 239).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 239).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 239).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 239).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 239).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 239).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 239).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 239).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 239).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 239).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 239).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 239).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 239).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 239).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 239).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 239).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 239).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 239).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 239).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 239).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 239).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 239).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 239).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 239).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 239).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 239).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 239).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 239).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 239).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 239).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 239).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 239).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 239).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 239).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 239).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 239).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 239).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 239).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 239).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 239).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 239).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 239).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 239).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 239).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 239).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 239).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 239).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 239).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 239).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 239).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 239).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 239).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 239).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 239).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 239).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 239).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 239).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 239).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 239).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 239).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 239).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 239).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 239).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 239).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 239).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 239).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 239).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 239).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 239).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 239).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 239).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 239).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 239).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 239).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 239).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 239).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 239).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 239).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 239).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 239).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 239).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 239).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 239).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 239).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 239).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 239).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 239).val = 165 := rfl
@[simp] theorem fin166 : (166 : Fin 239).val = 166 := rfl
@[simp] theorem fin167 : (167 : Fin 239).val = 167 := rfl
@[simp] theorem fin168 : (168 : Fin 239).val = 168 := rfl
@[simp] theorem fin169 : (169 : Fin 239).val = 169 := rfl
@[simp] theorem fin170 : (170 : Fin 239).val = 170 := rfl
@[simp] theorem fin171 : (171 : Fin 239).val = 171 := rfl
@[simp] theorem fin172 : (172 : Fin 239).val = 172 := rfl
@[simp] theorem fin173 : (173 : Fin 239).val = 173 := rfl
@[simp] theorem fin174 : (174 : Fin 239).val = 174 := rfl
@[simp] theorem fin175 : (175 : Fin 239).val = 175 := rfl
@[simp] theorem fin176 : (176 : Fin 239).val = 176 := rfl
@[simp] theorem fin177 : (177 : Fin 239).val = 177 := rfl
@[simp] theorem fin178 : (178 : Fin 239).val = 178 := rfl
@[simp] theorem fin179 : (179 : Fin 239).val = 179 := rfl
@[simp] theorem fin180 : (180 : Fin 239).val = 180 := rfl
@[simp] theorem fin181 : (181 : Fin 239).val = 181 := rfl
@[simp] theorem fin182 : (182 : Fin 239).val = 182 := rfl
@[simp] theorem fin183 : (183 : Fin 239).val = 183 := rfl
@[simp] theorem fin184 : (184 : Fin 239).val = 184 := rfl
@[simp] theorem fin185 : (185 : Fin 239).val = 185 := rfl
@[simp] theorem fin186 : (186 : Fin 239).val = 186 := rfl
@[simp] theorem fin187 : (187 : Fin 239).val = 187 := rfl
@[simp] theorem fin188 : (188 : Fin 239).val = 188 := rfl
@[simp] theorem fin189 : (189 : Fin 239).val = 189 := rfl
@[simp] theorem fin190 : (190 : Fin 239).val = 190 := rfl
@[simp] theorem fin191 : (191 : Fin 239).val = 191 := rfl
@[simp] theorem fin192 : (192 : Fin 239).val = 192 := rfl
@[simp] theorem fin193 : (193 : Fin 239).val = 193 := rfl
@[simp] theorem fin194 : (194 : Fin 239).val = 194 := rfl
@[simp] theorem fin195 : (195 : Fin 239).val = 195 := rfl
@[simp] theorem fin196 : (196 : Fin 239).val = 196 := rfl
@[simp] theorem fin197 : (197 : Fin 239).val = 197 := rfl
@[simp] theorem fin198 : (198 : Fin 239).val = 198 := rfl
@[simp] theorem fin199 : (199 : Fin 239).val = 199 := rfl
@[simp] theorem fin200 : (200 : Fin 239).val = 200 := rfl
@[simp] theorem fin201 : (201 : Fin 239).val = 201 := rfl
@[simp] theorem fin202 : (202 : Fin 239).val = 202 := rfl
@[simp] theorem fin203 : (203 : Fin 239).val = 203 := rfl
@[simp] theorem fin204 : (204 : Fin 239).val = 204 := rfl
@[simp] theorem fin205 : (205 : Fin 239).val = 205 := rfl
@[simp] theorem fin206 : (206 : Fin 239).val = 206 := rfl
@[simp] theorem fin207 : (207 : Fin 239).val = 207 := rfl
@[simp] theorem fin208 : (208 : Fin 239).val = 208 := rfl
@[simp] theorem fin209 : (209 : Fin 239).val = 209 := rfl
@[simp] theorem fin210 : (210 : Fin 239).val = 210 := rfl
@[simp] theorem fin211 : (211 : Fin 239).val = 211 := rfl
@[simp] theorem fin212 : (212 : Fin 239).val = 212 := rfl
@[simp] theorem fin213 : (213 : Fin 239).val = 213 := rfl
@[simp] theorem fin214 : (214 : Fin 239).val = 214 := rfl
@[simp] theorem fin215 : (215 : Fin 239).val = 215 := rfl
@[simp] theorem fin216 : (216 : Fin 239).val = 216 := rfl
@[simp] theorem fin217 : (217 : Fin 239).val = 217 := rfl
@[simp] theorem fin218 : (218 : Fin 239).val = 218 := rfl
@[simp] theorem fin219 : (219 : Fin 239).val = 219 := rfl
@[simp] theorem fin220 : (220 : Fin 239).val = 220 := rfl
@[simp] theorem fin221 : (221 : Fin 239).val = 221 := rfl
@[simp] theorem fin222 : (222 : Fin 239).val = 222 := rfl
@[simp] theorem fin223 : (223 : Fin 239).val = 223 := rfl
@[simp] theorem fin224 : (224 : Fin 239).val = 224 := rfl
@[simp] theorem fin225 : (225 : Fin 239).val = 225 := rfl
@[simp] theorem fin226 : (226 : Fin 239).val = 226 := rfl
@[simp] theorem fin227 : (227 : Fin 239).val = 227 := rfl
@[simp] theorem fin228 : (228 : Fin 239).val = 228 := rfl
@[simp] theorem fin229 : (229 : Fin 239).val = 229 := rfl
@[simp] theorem fin230 : (230 : Fin 239).val = 230 := rfl
@[simp] theorem fin231 : (231 : Fin 239).val = 231 := rfl
@[simp] theorem fin232 : (232 : Fin 239).val = 232 := rfl
@[simp] theorem fin233 : (233 : Fin 239).val = 233 := rfl
@[simp] theorem fin234 : (234 : Fin 239).val = 234 := rfl
@[simp] theorem fin235 : (235 : Fin 239).val = 235 := rfl
@[simp] theorem fin236 : (236 : Fin 239).val = 236 := rfl
@[simp] theorem fin237 : (237 : Fin 239).val = 237 := rfl
@[simp] theorem fin238 : (238 : Fin 239).val = 238 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_rpc_sub_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.RpcSub.X86_64
