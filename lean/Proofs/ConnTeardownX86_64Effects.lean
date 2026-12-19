import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.ConnTeardownX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnTeardown.X86_64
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

def effect (i : Fin 213) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 248 s.flags)).setReg .q .rsp (s.regs.rsp-248)).setRip (s.rip+7)
  | 1 => store s (s.regs.rsp+16) s.regs.rdi 5
  | 2 => store s (s.regs.rsp+24) s.regs.rdx 5
  | 3 => load s .rcx s.regs.rcx 3
  | 4 => store s (s.regs.rsp+32) s.regs.rcx 5
  | 5 => load s .r8 s.regs.rsi 3
  | 6 => store s (s.regs.rsp+40) s.regs.r8 5
  | 7 => load s .r8 (s.regs.rsi+8) 4
  | 8 => store s (s.regs.rsp+48) s.regs.r8 5
  | 9 => load s .rdi (s.regs.rsp+16) 5
  | 10 => load s .r8 (s.regs.rsp+48) 5
  | 11 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 12 => load s .rcx (s.regs.r8+1520) 7
  | 13 => (s.setFlags (Flags.sub .q s.regs.rcx 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 14 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 400) else s.setRip (s.rip+6)
  | 15 => store s (s.regs.rsp+88) s.regs.rcx 5
  | 16 => load s .r9 (s.regs.rdi+1312) 7
  | 17 => (s.setReg .q .r10 368).setRip (s.rip+7)
  | 18 => ShellSize.X86_64.multiplied s .rcx s.regs.rcx s.regs.r10 4
  | 19 => plus s .rcx s.regs.rcx s.regs.r9 3
  | 20 => store s (s.regs.rsp+64) s.regs.rcx 5
  | 21 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 22 => load s .r10 (s.regs.rcx+312) 7
  | 23 => store s (s.regs.rsp+72) s.regs.r10 5
  | 24 => load s .r10 (s.regs.rcx+288) 7
  | 25 => store s (s.regs.rsp+80) s.regs.r10 5
  | 26 => load s .r10 (s.regs.rsp+48) 5
  | 27 => store s (s.regs.rsp+96) s.regs.r10 5
  | 28 => plus s .r10 s.regs.r10 1520 7
  | 29 => store s (s.regs.rsp+104) s.regs.r10 5
  | 30 => load s .r10 (s.regs.r8+1528) 7
  | 31 => store s (s.regs.rsp+176) s.regs.r10 8
  | 32 => load s .r10 (s.regs.r8+1544) 7
  | 33 => store s (s.regs.rsp+184) s.regs.r10 8
  | 34 => load s .r10 (s.regs.r8+1464) 7
  | 35 => store s (s.regs.rsp+192) s.regs.r10 8
  | 36 => load s .r10 (s.regs.rcx+24) 4
  | 37 => store s (s.regs.rsp+128) s.regs.r10 8
  | 38 => load s .r10 (s.regs.rcx+96) 4
  | 39 => store s (s.regs.rsp+136) s.regs.r10 8
  | 40 => load s .r10 (s.regs.rcx+104) 4
  | 41 => store s (s.regs.rsp+144) s.regs.r10 8
  | 42 => load s .r10 s.regs.rcx 3
  | 43 => shiftLeft s .r10 s.regs.r10 32 4
  | 44 => load s .r11 (s.regs.rsp+88) 5
  | 45 =>
    let v := s.regs.r11 ||| s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+3)
  | 46 => store s (s.regs.rsp+224) s.regs.r11 8
  | 47 => shiftRight s .r10 s.regs.r10 32 4
  | 48 => store s (s.regs.rsp+152) s.regs.r10 8
  | 49 => (s.setReg .q .r10 7).setRip (s.rip+7)
  | 50 => store s (s.regs.rsp+232) s.regs.r10 8
  | 51 => (s.setReg .q .r10 18446744073709551615).setRip (s.rip+7)
  | 52 => store s (s.regs.rsp+168) s.regs.r10 8
  | 53 => load s .r11 (s.regs.rcx+112) 4
  | 54 => store s (s.regs.rsp+160) s.regs.r11 8
  | 55 => (s.setReg .q .r10 0).setRip (s.rip+7)
  | 56 => store s (s.regs.rsp+112) s.regs.r10 5
  | 57 => (s.setFlags (Flags.sub .q s.regs.r11 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 58 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 23) else s.setRip (s.rip+2)
  | 59 => (s.setReg .q .r10 368).setRip (s.rip+7)
  | 60 => ShellSize.X86_64.multiplied s .r11 s.regs.r11 s.regs.r10 4
  | 61 => plus s .r11 s.regs.r11 s.regs.r9 3
  | 62 => plus s .r11 s.regs.r11 120 4
  | 63 => store s (s.regs.rsp+112) s.regs.r11 5
  | 64 => (s.setReg .q .r10 0).setRip (s.rip+7)
  | 65 => store s (s.regs.rsp+120) s.regs.r10 5
  | 66 => load s .r10 (s.regs.rcx+32) 4
  | 67 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 68 => (s.setFlags (Flags.sub .q s.regs.r10 2 s.flags)).setRip (s.rip+4)
  | 69 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 75) else s.setRip (s.rip+2)
  | 70 => load s .r10 (s.regs.rcx+56) 4
  | 71 => (s.setFlags (Flags.sub .q s.regs.r10 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 72 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 65) else s.setRip (s.rip+2)
  | 73 => (s.setReg .q .r11 184).setRip (s.rip+7)
  | 74 => ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r11 4
  | 75 => load s .r11 (s.regs.rdi+1328) 7
  | 76 => plus s .r10 s.regs.r10 s.regs.r11 3
  | 77 => store s (s.regs.rsp+120) s.regs.r10 5
  | 78 => plus s .r10 s.regs.r10 s.regs.rdi 3
  | 79 => load s .r11 (s.regs.r10+80) 4
  | 80 => store s (s.regs.rsp+200) s.regs.r11 8
  | 81 => load s .r11 (s.regs.r10+88) 4
  | 82 => store s (s.regs.rsp+208) s.regs.r11 8
  | 83 => load s .r11 (s.regs.r10+72) 4
  | 84 => store s (s.regs.rsp+216) s.regs.r11 8
  | 85 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 86 => load s .rdx (s.regs.rsp+24) 5
  | 87 => callEffect (-4067) s
  | 88 => s.setRip (s.rip + 5 + (-430))
  | 89 => load s .rcx (s.regs.r8+16) 4
  | 90 => (s.setFlags (Flags.sub .q s.regs.rcx 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 91 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 329) else s.setRip (s.rip+6)
  | 92 => (s.setReg .q .r9 18446744073709551615).setRip (s.rip+7)
  | 93 => store s (s.regs.r8+16) s.regs.r9 4
  | 94 => store s (s.regs.rsp+64) s.regs.rcx 5
  | 95 => load s .r10 (s.regs.rsp+48) 5
  | 96 => store s (s.regs.rsp+72) s.regs.r10 5
  | 97 => (s.setReg .q .r9 184).setRip (s.rip+7)
  | 98 => ShellSize.X86_64.multiplied s .rcx s.regs.rcx s.regs.r9 4
  | 99 => load s .r9 (s.regs.rdi+1328) 7
  | 100 => plus s .rcx s.regs.rcx s.regs.r9 3
  | 101 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 102 => store s (s.regs.rsp+56) s.regs.rcx 5
  | 103 => load s .r9 (s.regs.rcx+8) 4
  | 104 => (s.setReg .q .r11 1680).setRip (s.rip+7)
  | 105 => ShellSize.X86_64.multiplied s .r9 s.regs.r9 s.regs.r11 4
  | 106 => load s .r11 (s.regs.rdi+1296) 7
  | 107 => plus s .r9 s.regs.r9 s.regs.r11 3
  | 108 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.r10 s.flags)).setRip (s.rip+3)
  | 109 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 382) else s.setRip (s.rip+6)
  | 110 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 111 => (s.setReg .q .rdx (s.regs.rsp+80)).setRip (s.rip+5)
  | 112 => callEffect (-82830) s
  | 113 => load s .rcx (s.regs.rsp+80) 5
  | 114 => (s.setFlags (Flags.sub .q s.regs.rcx 0 s.flags)).setRip (s.rip+4)
  | 115 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 114) else s.setRip (s.rip+2)
  | 116 => load s .rdi (s.regs.rsp+16) 5
  | 117 => load s .r8 (s.regs.rsp+56) 5
  | 118 => load s .r9 (s.regs.rdi+1296) 7
  | 119 => (s.setReg .q .r10 s.regs.rcx).setRip (s.rip+3)
  | 120 => ((s.setFlags (Flags.sub .q s.regs.r10 s.regs.r9 s.flags)).setReg .q .r10 (s.regs.r10-s.regs.r9)).setRip (s.rip+3)
  | 121 => (s.setReg .q .r9 7280992178).setRip (s.rip+10)
  | 122 => ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r9 4
  | 123 => shiftLeft s .r10 s.regs.r10 27 4
  | 124 => shiftRight s .r10 s.regs.r10 32 4
  | 125 => store s (s.regs.r8+8) s.regs.r10 4
  | 126 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 127 => load s .r9 (s.regs.rcx+8) 4
  | 128 =>
    let v := s.regs.r9 &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 129 => load s .r10 (s.regs.r8+72) 4
  | 130 =>
    let v := s.regs.r10 &&& 18446744073709551614
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)
  | 131 =>
    let v := s.regs.r10 ||| s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+3)
  | 132 => store s (s.regs.r8+72) s.regs.r10 4
  | 133 => load s .r9 (s.regs.rcx+48) 4
  | 134 => store s (s.regs.r8+96) s.regs.r9 4
  | 135 => load s .r9 (s.regs.rcx+56) 4
  | 136 => store s (s.regs.r8+104) s.regs.r9 4
  | 137 => load s .r9 (s.regs.rcx+32) 4
  | 138 => store s (s.regs.r8+112) s.regs.r9 4
  | 139 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 140 => callEffect (-58470) s
  | 141 => s.setRip (s.rip + 5 + 242)
  | 142 => load s .rdi (s.regs.rsp+16) 5
  | 143 => load s .rcx (s.regs.rsp+32) 5
  | 144 => store s (s.regs.rsp+72) s.regs.rcx 5
  | 145 => load s .rcx (s.regs.rdi+1352) 7
  | 146 => store s (s.regs.rsp+80) s.regs.rcx 5
  | 147 => load s .r8 (s.regs.rsp+64) 5
  | 148 => ShellSize.X86_64.multiplied s .rcx s.regs.rcx s.regs.r8 4
  | 149 => shiftLeft s .rcx s.regs.rcx 6 4
  | 150 => load s .r8 (s.regs.rdi+1360) 7
  | 151 => plus s .rcx s.regs.rcx s.regs.r8 3
  | 152 => store s (s.regs.rsp+88) s.regs.rcx 5
  | 153 => load s .r8 (s.regs.rdi+1344) 7
  | 154 => store s (s.regs.rsp+96) s.regs.r8 5
  | 155 => load s .r8 (s.regs.rsp+56) 5
  | 156 => ((s.setFlags (Flags.sub .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8-s.regs.rdi)).setRip (s.rip+3)
  | 157 => store s (s.regs.rsp+104) s.regs.r8 5
  | 158 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 159 => load s .rdx (s.regs.rsp+24) 5
  | 160 => callEffect (-21242) s
  | 161 => s.setRip (s.rip + 5 + 142)
  | 162 => load s .rcx (s.regs.r8+8) 4
  | 163 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 164 =>
    let v := s.regs.r9 &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 165 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 166 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 125) else s.setRip (s.rip+2)
  | 167 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 168 =>
    let v := s.regs.r9 &&& 256
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+7)
  | 169 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 170 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 109) else s.setRip (s.rip+2)
  | 171 =>
    let v := s.regs.rcx ||| 256
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rcx v).setRip (s.rip+7)
  | 172 => store s (s.regs.r8+8) s.regs.rcx 4
  | 173 => (s.setReg .q .r9 32).setRip (s.rip+7)
  | 174 => store s (s.regs.rsp+64) s.regs.r9 5
  | 175 => (s.setReg .q .r9 9).setRip (s.rip+7)
  | 176 => store s (s.regs.rsp+72) s.regs.r9 5
  | 177 => load s .rdi (s.regs.rsp+24) 5
  | 178 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 179 => callEffect (-114146) s
  | 180 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 181 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 53) else s.setRip (s.rip+2)
  | 182 => load s .rcx (s.regs.rsp+24) 5
  | 183 => load s .r9 (s.regs.rcx+8) 4
  | 184 => load s .r10 (s.regs.rcx+16) 4
  | 185 => plus s .rcx s.regs.rcx s.regs.r9 3
  | 186 => plus s .rcx s.regs.rcx s.regs.r10 3
  | 187 => ((s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setReg .q .rcx (s.regs.rcx-32)).setRip (s.rip+4)
  | 188 => load s .rdi (s.regs.rsp+16) 5
  | 189 => load s .r8 (s.regs.rsp+48) 5
  | 190 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 191 => load s .r9 (s.regs.r8+24) 4
  | 192 => store s (s.regs.rcx+16) s.regs.r9 4
  | 193 => load s .r9 (s.regs.rsp+40) 5
  | 194 => store s (s.regs.rcx+24) s.regs.r9 4
  | 195 => load s .rdi (s.regs.rsp+16) 5
  | 196 => load s .r8 (s.regs.rsp+48) 5
  | 197 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 198 => load s .r9 (s.regs.r8+128) 7
  | 199 => store s (s.regs.rsp+64) s.regs.r9 5
  | 200 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 201 => callEffect (-115184) s
  | 202 => load s .rdi (s.regs.rsp+16) 5
  | 203 => load s .r8 (s.regs.rsp+48) 5
  | 204 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 205 => (s.setReg .q .r9 0).setRip (s.rip+7)
  | 206 => store s (s.regs.r8+128) s.regs.r9 7
  | 207 => store s (s.regs.r8+136) s.regs.r9 7
  | 208 => store s (s.regs.r8+152) s.regs.r9 7
  | 209 => store s (s.regs.r8+1624) s.regs.r9 7
  | 210 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 211 => plus s .rsp s.regs.rsp 248 7
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 213).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 213).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 213).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 213).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 213).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 213).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 213).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 213).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 213).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 213).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 213).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 213).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 213).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 213).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 213).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 213).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 213).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 213).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 213).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 213).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 213).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 213).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 213).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 213).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 213).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 213).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 213).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 213).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 213).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 213).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 213).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 213).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 213).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 213).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 213).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 213).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 213).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 213).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 213).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 213).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 213).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 213).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 213).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 213).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 213).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 213).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 213).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 213).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 213).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 213).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 213).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 213).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 213).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 213).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 213).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 213).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 213).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 213).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 213).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 213).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 213).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 213).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 213).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 213).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 213).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 213).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 213).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 213).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 213).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 213).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 213).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 213).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 213).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 213).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 213).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 213).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 213).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 213).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 213).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 213).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 213).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 213).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 213).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 213).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 213).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 213).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 213).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 213).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 213).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 213).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 213).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 213).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 213).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 213).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 213).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 213).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 213).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 213).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 213).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 213).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 213).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 213).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 213).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 213).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 213).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 213).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 213).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 213).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 213).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 213).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 213).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 213).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 213).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 213).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 213).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 213).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 213).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 213).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 213).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 213).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 213).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 213).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 213).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 213).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 213).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 213).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 213).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 213).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 213).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 213).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 213).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 213).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 213).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 213).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 213).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 213).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 213).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 213).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 213).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 213).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 213).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 213).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 213).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 213).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 213).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 213).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 213).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 213).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 213).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 213).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 213).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 213).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 213).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 213).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 213).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 213).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 213).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 213).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 213).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 213).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 213).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 213).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 213).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 213).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 213).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 213).val = 165 := rfl
@[simp] theorem fin166 : (166 : Fin 213).val = 166 := rfl
@[simp] theorem fin167 : (167 : Fin 213).val = 167 := rfl
@[simp] theorem fin168 : (168 : Fin 213).val = 168 := rfl
@[simp] theorem fin169 : (169 : Fin 213).val = 169 := rfl
@[simp] theorem fin170 : (170 : Fin 213).val = 170 := rfl
@[simp] theorem fin171 : (171 : Fin 213).val = 171 := rfl
@[simp] theorem fin172 : (172 : Fin 213).val = 172 := rfl
@[simp] theorem fin173 : (173 : Fin 213).val = 173 := rfl
@[simp] theorem fin174 : (174 : Fin 213).val = 174 := rfl
@[simp] theorem fin175 : (175 : Fin 213).val = 175 := rfl
@[simp] theorem fin176 : (176 : Fin 213).val = 176 := rfl
@[simp] theorem fin177 : (177 : Fin 213).val = 177 := rfl
@[simp] theorem fin178 : (178 : Fin 213).val = 178 := rfl
@[simp] theorem fin179 : (179 : Fin 213).val = 179 := rfl
@[simp] theorem fin180 : (180 : Fin 213).val = 180 := rfl
@[simp] theorem fin181 : (181 : Fin 213).val = 181 := rfl
@[simp] theorem fin182 : (182 : Fin 213).val = 182 := rfl
@[simp] theorem fin183 : (183 : Fin 213).val = 183 := rfl
@[simp] theorem fin184 : (184 : Fin 213).val = 184 := rfl
@[simp] theorem fin185 : (185 : Fin 213).val = 185 := rfl
@[simp] theorem fin186 : (186 : Fin 213).val = 186 := rfl
@[simp] theorem fin187 : (187 : Fin 213).val = 187 := rfl
@[simp] theorem fin188 : (188 : Fin 213).val = 188 := rfl
@[simp] theorem fin189 : (189 : Fin 213).val = 189 := rfl
@[simp] theorem fin190 : (190 : Fin 213).val = 190 := rfl
@[simp] theorem fin191 : (191 : Fin 213).val = 191 := rfl
@[simp] theorem fin192 : (192 : Fin 213).val = 192 := rfl
@[simp] theorem fin193 : (193 : Fin 213).val = 193 := rfl
@[simp] theorem fin194 : (194 : Fin 213).val = 194 := rfl
@[simp] theorem fin195 : (195 : Fin 213).val = 195 := rfl
@[simp] theorem fin196 : (196 : Fin 213).val = 196 := rfl
@[simp] theorem fin197 : (197 : Fin 213).val = 197 := rfl
@[simp] theorem fin198 : (198 : Fin 213).val = 198 := rfl
@[simp] theorem fin199 : (199 : Fin 213).val = 199 := rfl
@[simp] theorem fin200 : (200 : Fin 213).val = 200 := rfl
@[simp] theorem fin201 : (201 : Fin 213).val = 201 := rfl
@[simp] theorem fin202 : (202 : Fin 213).val = 202 := rfl
@[simp] theorem fin203 : (203 : Fin 213).val = 203 := rfl
@[simp] theorem fin204 : (204 : Fin 213).val = 204 := rfl
@[simp] theorem fin205 : (205 : Fin 213).val = 205 := rfl
@[simp] theorem fin206 : (206 : Fin 213).val = 206 := rfl
@[simp] theorem fin207 : (207 : Fin 213).val = 207 := rfl
@[simp] theorem fin208 : (208 : Fin 213).val = 208 := rfl
@[simp] theorem fin209 : (209 : Fin 213).val = 209 := rfl
@[simp] theorem fin210 : (210 : Fin 213).val = 210 := rfl
@[simp] theorem fin211 : (211 : Fin 213).val = 211 := rfl
@[simp] theorem fin212 : (212 : Fin 213).val = 212 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_conn_teardown_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.ConnTeardown.X86_64
