import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.MplexFrameX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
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

def effect (i : Fin 194) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 264 s.flags)).setReg .q .rsp (s.regs.rsp-264)).setRip (s.rip+7)
  | 1 => store s (s.regs.rsp+16) s.regs.rdi 5
  | 2 => store s (s.regs.rsp+24) s.regs.rdx 5
  | 3 => store s (s.regs.rsp+32) s.regs.rcx 5
  | 4 => store s (s.regs.rsp+56) s.regs.rsi 5
  | 5 => load s .r8 s.regs.rsi 3
  | 6 => store s (s.regs.rsp+48) s.regs.r8 5
  | 7 => load s .r9 (s.regs.rsi+16) 4
  | 8 => (s.setReg .q .r10 1).setRip (s.rip+7)
  | 9 => shiftLeft s .r10 s.regs.r10 20 4
  | 10 => plus s .r10 s.regs.r10 1 4
  | 11 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.r10 s.flags)).setRip (s.rip+3)
  | 12 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 879) else s.setRip (s.rip+6)
  | 13 => load s .r10 (s.regs.rsi+8) 4
  | 14 => shiftRight s .r10 s.regs.r10 31 4
  | 15 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 16 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 861) else s.setRip (s.rip+6)
  | 17 => load s .r10 (s.regs.rsi+8) 4
  | 18 =>
    let v := s.regs.r10 &&& 7
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)
  | 19 => (s.setFlags (Flags.sub .q s.regs.r10 7 s.flags)).setRip (s.rip+4)
  | 20 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 843) else s.setRip (s.rip+6)
  | 21 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 22 => store s (s.regs.r8+1472) s.regs.r9 7
  | 23 => (s.setReg .q .r11 18446744073709551615).setRip (s.rip+7)
  | 24 => store s (s.regs.r8+1464) s.regs.r11 7
  | 25 => (s.setReg .q .r11 0).setRip (s.rip+7)
  | 26 => store s (s.regs.r8+1480) s.regs.r11 7
  | 27 => load s .r9 (s.regs.r8+1520) 7
  | 28 => store s (s.regs.rsp+64) s.regs.r9 5
  | 29 => load s .r9 (s.regs.rsi+8) 4
  | 30 => shiftRight s .r9 s.regs.r9 3 4
  | 31 => store s (s.regs.rsp+72) s.regs.r9 5
  | 32 =>
    let v := s.regs.r10 &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)
  | 33 => store s (s.regs.rsp+80) s.regs.r10 5
  | 34 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 35 => (s.setReg .q .rdx (s.regs.rsp+88)).setRip (s.rip+5)
  | 36 => callEffect (-87674) s
  | 37 => load s .rsi (s.regs.rsp+56) 5
  | 38 => load s .r9 (s.regs.rsi+8) 4
  | 39 =>
    let v := s.regs.r9 &&& 7
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 40 => load s .r8 (s.regs.rsp+88) 5
  | 41 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 42 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 118) else s.setRip (s.rip+2)
  | 43 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 44 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 722) else s.setRip (s.rip+6)
  | 45 => load s .rdi (s.regs.rsp+16) 5
  | 46 => load s .r8 (s.regs.rsp+48) 5
  | 47 => store s (s.regs.rsp+64) s.regs.r8 5
  | 48 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 49 => (s.setReg .q .rdx (s.regs.rsp+88)).setRip (s.rip+5)
  | 50 => callEffect (-94970) s
  | 51 => load s .r8 (s.regs.rsp+88) 5
  | 52 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 53 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 702) else s.setRip (s.rip+6)
  | 54 => load s .rdi (s.regs.rsp+16) 5
  | 55 => load s .r8 (s.regs.rsp+48) 5
  | 56 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 57 => load s .rsi (s.regs.rsp+56) 5
  | 58 => load s .r9 (s.regs.rsi+8) 4
  | 59 => plus s .r9 s.regs.r9 5 4
  | 60 => store s (s.regs.rsp+64) s.regs.r9 5
  | 61 => plus s .r8 s.regs.r8 1632 7
  | 62 => store s (s.regs.rsp+72) s.regs.r8 5
  | 63 => load s .rdi (s.regs.rsp+72) 5
  | 64 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 65 => callEffect (-87731) s
  | 66 => s.setRip (s.rip + 5 + 639)
  | 67 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 68 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 629) else s.setRip (s.rip+6)
  | 69 => load s .rdi (s.regs.rsp+16) 5
  | 70 => (s.setReg .q .rsi (s.regs.rsp+88)).setRip (s.rip+5)
  | 71 => (s.setReg .q .rdx (s.regs.rsp+96)).setRip (s.rip+5)
  | 72 => callEffect (-95254) s
  | 73 => load s .rdi (s.regs.rsp+16) 5
  | 74 => load s .r8 (s.regs.rsp+48) 5
  | 75 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 76 => load s .rcx (s.regs.rsp+96) 5
  | 77 => store s (s.regs.r8+1464) s.regs.rcx 7
  | 78 => load s .rsi (s.regs.rsp+56) 5
  | 79 => load s .r9 (s.regs.rsi+8) 4
  | 80 =>
    let v := s.regs.r9 &&& 7
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 81 => (s.setFlags (Flags.sub .q s.regs.r9 3 s.flags)).setRip (s.rip+4)
  | 82 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 33) else s.setRip (s.rip+2)
  | 83 => load s .r10 (s.regs.rsi+16) 4
  | 84 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 85 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 551) else s.setRip (s.rip+6)
  | 86 => (s.setReg .q .r10 18446744073709551615).setRip (s.rip+7)
  | 87 => store s (s.regs.r8+1464) s.regs.r10 7
  | 88 => s.setRip (s.rip + 5 + 532)
  | 89 => (s.setFlags (Flags.sub .q s.regs.r9 5 s.flags)).setRip (s.rip+4)
  | 90 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 9) else s.setRip (s.rip+2)
  | 91 => (s.setReg .q .r10 4).setRip (s.rip+7)
  | 92 => s.setRip (s.rip + 2 + 7)
  | 93 => (s.setReg .q .r10 8).setRip (s.rip+7)
  | 94 => store s (s.regs.r8+1480) s.regs.r10 7
  | 95 => load s .r10 (s.regs.rsi+16) 4
  | 96 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 97 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 489) else s.setRip (s.rip+6)
  | 98 => load s .r9 (s.regs.rsp+88) 5
  | 99 => store s (s.regs.rsp+64) s.regs.r9 5
  | 100 => plus s .r9 s.regs.r9 s.regs.rdi 3
  | 101 => load s .r10 (s.regs.rsp+48) 5
  | 102 => store s (s.regs.rsp+240) s.regs.r10 8
  | 103 => (s.setReg .q .r10 1).setRip (s.rip+7)
  | 104 => store s (s.regs.rsp+248) s.regs.r10 8
  | 105 => load s .r10 s.regs.r9 3
  | 106 => shiftLeft s .r10 s.regs.r10 32 4
  | 107 =>
    let v := s.regs.r10 ||| s.regs.rcx
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+3)
  | 108 => store s (s.regs.rsp+224) s.regs.r10 8
  | 109 => (s.setReg .q .r10 7).setRip (s.rip+7)
  | 110 => store s (s.regs.rsp+232) s.regs.r10 8
  | 111 => load s .r10 (s.regs.r8+1480) 7
  | 112 => (s.setFlags (Flags.sub .q s.regs.r10 4 s.flags)).setRip (s.rip+4)
  | 113 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 356) else s.setRip (s.rip+6)
  | 114 => store s (s.regs.rsp+88) s.regs.rcx 5
  | 115 => (s.setReg .q .rcx s.regs.r9).setRip (s.rip+3)
  | 116 => load s .r10 (s.regs.rcx+312) 7
  | 117 => store s (s.regs.rsp+72) s.regs.r10 5
  | 118 => load s .r10 (s.regs.rcx+288) 7
  | 119 => store s (s.regs.rsp+80) s.regs.r10 5
  | 120 => load s .r10 (s.regs.rsp+48) 5
  | 121 => store s (s.regs.rsp+96) s.regs.r10 5
  | 122 => plus s .r10 s.regs.r10 1520 7
  | 123 => store s (s.regs.rsp+104) s.regs.r10 5
  | 124 => load s .r10 (s.regs.r8+1528) 7
  | 125 => store s (s.regs.rsp+176) s.regs.r10 8
  | 126 => load s .r10 (s.regs.r8+1544) 7
  | 127 => store s (s.regs.rsp+184) s.regs.r10 8
  | 128 => load s .r10 (s.regs.rcx+24) 4
  | 129 => store s (s.regs.rsp+128) s.regs.r10 8
  | 130 => load s .r10 (s.regs.rcx+96) 4
  | 131 => store s (s.regs.rsp+136) s.regs.r10 8
  | 132 => load s .r10 (s.regs.rcx+104) 4
  | 133 => store s (s.regs.rsp+144) s.regs.r10 8
  | 134 => load s .r10 s.regs.rcx 3
  | 135 => shiftLeft s .r10 s.regs.r10 32 4
  | 136 => shiftRight s .r10 s.regs.r10 32 4
  | 137 => store s (s.regs.rsp+152) s.regs.r10 8
  | 138 => (s.setReg .q .r10 18446744073709551615).setRip (s.rip+7)
  | 139 => store s (s.regs.rsp+192) s.regs.r10 8
  | 140 => load s .r11 (s.regs.rcx+120) 4
  | 141 => store s (s.regs.rsp+168) s.regs.r11 8
  | 142 => load s .r9 (s.regs.rdi+1312) 7
  | 143 => (s.setFlags (Flags.sub .q s.regs.r11 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 144 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 23) else s.setRip (s.rip+2)
  | 145 => (s.setReg .q .r10 368).setRip (s.rip+7)
  | 146 => ShellSize.X86_64.multiplied s .r11 s.regs.r11 s.regs.r10 4
  | 147 => plus s .r11 s.regs.r11 s.regs.r9 3
  | 148 => plus s .r11 s.regs.r11 112 4
  | 149 => store s (s.regs.rsp+104) s.regs.r11 5
  | 150 => load s .r11 (s.regs.rcx+112) 4
  | 151 => store s (s.regs.rsp+160) s.regs.r11 8
  | 152 => (s.setReg .q .r10 0).setRip (s.rip+7)
  | 153 => store s (s.regs.rsp+112) s.regs.r10 5
  | 154 => (s.setFlags (Flags.sub .q s.regs.r11 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 155 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 23) else s.setRip (s.rip+2)
  | 156 => (s.setReg .q .r10 368).setRip (s.rip+7)
  | 157 => ShellSize.X86_64.multiplied s .r11 s.regs.r11 s.regs.r10 4
  | 158 => plus s .r11 s.regs.r11 s.regs.r9 3
  | 159 => plus s .r11 s.regs.r11 120 4
  | 160 => store s (s.regs.rsp+112) s.regs.r11 5
  | 161 => (s.setReg .q .r10 0).setRip (s.rip+7)
  | 162 => store s (s.regs.rsp+120) s.regs.r10 5
  | 163 => load s .r10 (s.regs.rcx+32) 4
  | 164 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 165 => (s.setFlags (Flags.sub .q s.regs.r10 2 s.flags)).setRip (s.rip+4)
  | 166 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 75) else s.setRip (s.rip+2)
  | 167 => load s .r10 (s.regs.rcx+56) 4
  | 168 => (s.setFlags (Flags.sub .q s.regs.r10 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 169 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 65) else s.setRip (s.rip+2)
  | 170 => (s.setReg .q .r11 184).setRip (s.rip+7)
  | 171 => ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r11 4
  | 172 => load s .r11 (s.regs.rdi+1328) 7
  | 173 => plus s .r10 s.regs.r10 s.regs.r11 3
  | 174 => store s (s.regs.rsp+120) s.regs.r10 5
  | 175 => plus s .r10 s.regs.r10 s.regs.rdi 3
  | 176 => load s .r11 (s.regs.r10+80) 4
  | 177 => store s (s.regs.rsp+200) s.regs.r11 8
  | 178 => load s .r11 (s.regs.r10+88) 4
  | 179 => store s (s.regs.rsp+208) s.regs.r11 8
  | 180 => load s .r11 (s.regs.r10+72) 4
  | 181 => store s (s.regs.rsp+216) s.regs.r11 8
  | 182 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 183 => load s .rdx (s.regs.rsp+24) 5
  | 184 => callEffect (-13772) s
  | 185 => s.setRip (s.rip + 2 + 25)
  | 186 => load s .rdi (s.regs.rsp+16) 5
  | 187 => load s .rsi (s.regs.rsp+56) 5
  | 188 => load s .rdx (s.regs.rsp+24) 5
  | 189 => load s .rcx (s.regs.rsp+32) 5
  | 190 => callEffect (-88343) s
  | 191 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 192 => plus s .rsp s.regs.rsp 264 7
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 194).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 194).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 194).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 194).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 194).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 194).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 194).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 194).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 194).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 194).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 194).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 194).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 194).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 194).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 194).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 194).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 194).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 194).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 194).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 194).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 194).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 194).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 194).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 194).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 194).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 194).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 194).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 194).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 194).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 194).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 194).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 194).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 194).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 194).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 194).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 194).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 194).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 194).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 194).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 194).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 194).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 194).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 194).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 194).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 194).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 194).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 194).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 194).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 194).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 194).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 194).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 194).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 194).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 194).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 194).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 194).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 194).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 194).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 194).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 194).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 194).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 194).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 194).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 194).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 194).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 194).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 194).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 194).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 194).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 194).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 194).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 194).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 194).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 194).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 194).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 194).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 194).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 194).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 194).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 194).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 194).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 194).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 194).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 194).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 194).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 194).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 194).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 194).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 194).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 194).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 194).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 194).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 194).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 194).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 194).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 194).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 194).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 194).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 194).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 194).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 194).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 194).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 194).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 194).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 194).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 194).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 194).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 194).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 194).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 194).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 194).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 194).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 194).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 194).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 194).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 194).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 194).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 194).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 194).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 194).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 194).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 194).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 194).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 194).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 194).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 194).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 194).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 194).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 194).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 194).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 194).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 194).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 194).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 194).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 194).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 194).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 194).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 194).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 194).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 194).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 194).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 194).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 194).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 194).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 194).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 194).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 194).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 194).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 194).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 194).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 194).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 194).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 194).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 194).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 194).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 194).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 194).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 194).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 194).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 194).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 194).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 194).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 194).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 194).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 194).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 194).val = 165 := rfl
@[simp] theorem fin166 : (166 : Fin 194).val = 166 := rfl
@[simp] theorem fin167 : (167 : Fin 194).val = 167 := rfl
@[simp] theorem fin168 : (168 : Fin 194).val = 168 := rfl
@[simp] theorem fin169 : (169 : Fin 194).val = 169 := rfl
@[simp] theorem fin170 : (170 : Fin 194).val = 170 := rfl
@[simp] theorem fin171 : (171 : Fin 194).val = 171 := rfl
@[simp] theorem fin172 : (172 : Fin 194).val = 172 := rfl
@[simp] theorem fin173 : (173 : Fin 194).val = 173 := rfl
@[simp] theorem fin174 : (174 : Fin 194).val = 174 := rfl
@[simp] theorem fin175 : (175 : Fin 194).val = 175 := rfl
@[simp] theorem fin176 : (176 : Fin 194).val = 176 := rfl
@[simp] theorem fin177 : (177 : Fin 194).val = 177 := rfl
@[simp] theorem fin178 : (178 : Fin 194).val = 178 := rfl
@[simp] theorem fin179 : (179 : Fin 194).val = 179 := rfl
@[simp] theorem fin180 : (180 : Fin 194).val = 180 := rfl
@[simp] theorem fin181 : (181 : Fin 194).val = 181 := rfl
@[simp] theorem fin182 : (182 : Fin 194).val = 182 := rfl
@[simp] theorem fin183 : (183 : Fin 194).val = 183 := rfl
@[simp] theorem fin184 : (184 : Fin 194).val = 184 := rfl
@[simp] theorem fin185 : (185 : Fin 194).val = 185 := rfl
@[simp] theorem fin186 : (186 : Fin 194).val = 186 := rfl
@[simp] theorem fin187 : (187 : Fin 194).val = 187 := rfl
@[simp] theorem fin188 : (188 : Fin 194).val = 188 := rfl
@[simp] theorem fin189 : (189 : Fin 194).val = 189 := rfl
@[simp] theorem fin190 : (190 : Fin 194).val = 190 := rfl
@[simp] theorem fin191 : (191 : Fin 194).val = 191 := rfl
@[simp] theorem fin192 : (192 : Fin 194).val = 192 := rfl
@[simp] theorem fin193 : (193 : Fin 194).val = 193 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_mplex_frame_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.MplexFrame.X86_64
