import Proofs.ConnTeardownX86_64Enter

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

@[simp] theorem exec0 (s : Cpu) : effect 0 s = (
    ((s.setFlags (Flags.sub .q s.regs.rsp 248 s.flags)).setReg .q .rsp (s.regs.rsp-248)).setRip (s.rip+7)) := rfl
@[simp] theorem observe0 (s : Cpu) : observationAt s 0 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off0 : offsets[0]?.getD 0 = 0 := rfl
@[simp] theorem exec1 (s : Cpu) : effect 1 s = (
    store s (s.regs.rsp+16) s.regs.rdi 5) := rfl
@[simp] theorem observe1 (s : Cpu) : observationAt s 1 =
    ⟨s.rip,5,none,some (s.regs.rsp+16,8)⟩ := rfl
@[simp] theorem off1 : offsets[1]?.getD 0 = 7 := rfl
@[simp] theorem exec2 (s : Cpu) : effect 2 s = (
    store s (s.regs.rsp+24) s.regs.rdx 5) := rfl
@[simp] theorem observe2 (s : Cpu) : observationAt s 2 =
    ⟨s.rip,5,none,some (s.regs.rsp+24,8)⟩ := rfl
@[simp] theorem off2 : offsets[2]?.getD 0 = 12 := rfl
@[simp] theorem exec3 (s : Cpu) : effect 3 s = (
    load s .rcx s.regs.rcx 3) := rfl
@[simp] theorem observe3 (s : Cpu) : observationAt s 3 =
    ⟨s.rip,3,some (s.regs.rcx,8),none⟩ := rfl
@[simp] theorem off3 : offsets[3]?.getD 0 = 17 := rfl
@[simp] theorem exec4 (s : Cpu) : effect 4 s = (
    store s (s.regs.rsp+32) s.regs.rcx 5) := rfl
@[simp] theorem observe4 (s : Cpu) : observationAt s 4 =
    ⟨s.rip,5,none,some (s.regs.rsp+32,8)⟩ := rfl
@[simp] theorem off4 : offsets[4]?.getD 0 = 20 := rfl
@[simp] theorem exec5 (s : Cpu) : effect 5 s = (
    load s .r8 s.regs.rsi 3) := rfl
@[simp] theorem observe5 (s : Cpu) : observationAt s 5 =
    ⟨s.rip,3,some (s.regs.rsi,8),none⟩ := rfl
@[simp] theorem off5 : offsets[5]?.getD 0 = 25 := rfl
@[simp] theorem exec6 (s : Cpu) : effect 6 s = (
    store s (s.regs.rsp+40) s.regs.r8 5) := rfl
@[simp] theorem observe6 (s : Cpu) : observationAt s 6 =
    ⟨s.rip,5,none,some (s.regs.rsp+40,8)⟩ := rfl
@[simp] theorem off6 : offsets[6]?.getD 0 = 28 := rfl
@[simp] theorem exec7 (s : Cpu) : effect 7 s = (
    load s .r8 (s.regs.rsi+8) 4) := rfl
@[simp] theorem observe7 (s : Cpu) : observationAt s 7 =
    ⟨s.rip,4,some (s.regs.rsi+8,8),none⟩ := rfl
@[simp] theorem off7 : offsets[7]?.getD 0 = 33 := rfl
@[simp] theorem exec8 (s : Cpu) : effect 8 s = (
    store s (s.regs.rsp+48) s.regs.r8 5) := rfl
@[simp] theorem observe8 (s : Cpu) : observationAt s 8 =
    ⟨s.rip,5,none,some (s.regs.rsp+48,8)⟩ := rfl
@[simp] theorem off8 : offsets[8]?.getD 0 = 37 := rfl
@[simp] theorem exec9 (s : Cpu) : effect 9 s = (
    load s .rdi (s.regs.rsp+16) 5) := rfl
@[simp] theorem observe9 (s : Cpu) : observationAt s 9 =
    ⟨s.rip,5,some (s.regs.rsp+16,8),none⟩ := rfl
@[simp] theorem off9 : offsets[9]?.getD 0 = 42 := rfl
@[simp] theorem exec10 (s : Cpu) : effect 10 s = (
    load s .r8 (s.regs.rsp+48) 5) := rfl
@[simp] theorem observe10 (s : Cpu) : observationAt s 10 =
    ⟨s.rip,5,some (s.regs.rsp+48,8),none⟩ := rfl
@[simp] theorem off10 : offsets[10]?.getD 0 = 47 := rfl
@[simp] theorem exec11 (s : Cpu) : effect 11 s = (
    plus s .r8 s.regs.r8 s.regs.rdi 3) := rfl
@[simp] theorem observe11 (s : Cpu) : observationAt s 11 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off11 : offsets[11]?.getD 0 = 52 := rfl
@[simp] theorem exec12 (s : Cpu) : effect 12 s = (
    load s .rcx (s.regs.r8+1520) 7) := rfl
@[simp] theorem observe12 (s : Cpu) : observationAt s 12 =
    ⟨s.rip,7,some (s.regs.r8+1520,8),none⟩ := rfl
@[simp] theorem off12 : offsets[12]?.getD 0 = 55 := rfl
@[simp] theorem exec13 (s : Cpu) : effect 13 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 18446744073709551615 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe13 (s : Cpu) : observationAt s 13 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off13 : offsets[13]?.getD 0 = 62 := rfl
@[simp] theorem exec14 (s : Cpu) : effect 14 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 400) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe14 (s : Cpu) : observationAt s 14 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off14 : offsets[14]?.getD 0 = 66 := rfl
@[simp] theorem target14 (s : Cpu) : destination 14 s = s.rip + 6 + 400 := rfl
@[simp] theorem exec15 (s : Cpu) : effect 15 s = (
    store s (s.regs.rsp+88) s.regs.rcx 5) := rfl
@[simp] theorem observe15 (s : Cpu) : observationAt s 15 =
    ⟨s.rip,5,none,some (s.regs.rsp+88,8)⟩ := rfl
@[simp] theorem off15 : offsets[15]?.getD 0 = 72 := rfl
@[simp] theorem exec16 (s : Cpu) : effect 16 s = (
    load s .r9 (s.regs.rdi+1312) 7) := rfl
@[simp] theorem observe16 (s : Cpu) : observationAt s 16 =
    ⟨s.rip,7,some (s.regs.rdi+1312,8),none⟩ := rfl
@[simp] theorem off16 : offsets[16]?.getD 0 = 77 := rfl
@[simp] theorem exec17 (s : Cpu) : effect 17 s = (
    (s.setReg .q .r10 368).setRip (s.rip+7)) := rfl
@[simp] theorem observe17 (s : Cpu) : observationAt s 17 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off17 : offsets[17]?.getD 0 = 84 := rfl
@[simp] theorem exec18 (s : Cpu) : effect 18 s = (
    ShellSize.X86_64.multiplied s .rcx s.regs.rcx s.regs.r10 4) := rfl
@[simp] theorem observe18 (s : Cpu) : observationAt s 18 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off18 : offsets[18]?.getD 0 = 91 := rfl
@[simp] theorem exec19 (s : Cpu) : effect 19 s = (
    plus s .rcx s.regs.rcx s.regs.r9 3) := rfl
@[simp] theorem observe19 (s : Cpu) : observationAt s 19 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off19 : offsets[19]?.getD 0 = 95 := rfl
@[simp] theorem exec20 (s : Cpu) : effect 20 s = (
    store s (s.regs.rsp+64) s.regs.rcx 5) := rfl
@[simp] theorem observe20 (s : Cpu) : observationAt s 20 =
    ⟨s.rip,5,none,some (s.regs.rsp+64,8)⟩ := rfl
@[simp] theorem off20 : offsets[20]?.getD 0 = 98 := rfl
@[simp] theorem exec21 (s : Cpu) : effect 21 s = (
    plus s .rcx s.regs.rcx s.regs.rdi 3) := rfl
@[simp] theorem observe21 (s : Cpu) : observationAt s 21 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off21 : offsets[21]?.getD 0 = 103 := rfl
@[simp] theorem exec22 (s : Cpu) : effect 22 s = (
    load s .r10 (s.regs.rcx+312) 7) := rfl
@[simp] theorem observe22 (s : Cpu) : observationAt s 22 =
    ⟨s.rip,7,some (s.regs.rcx+312,8),none⟩ := rfl
@[simp] theorem off22 : offsets[22]?.getD 0 = 106 := rfl
@[simp] theorem exec23 (s : Cpu) : effect 23 s = (
    store s (s.regs.rsp+72) s.regs.r10 5) := rfl
@[simp] theorem observe23 (s : Cpu) : observationAt s 23 =
    ⟨s.rip,5,none,some (s.regs.rsp+72,8)⟩ := rfl
@[simp] theorem off23 : offsets[23]?.getD 0 = 113 := rfl
@[simp] theorem exec24 (s : Cpu) : effect 24 s = (
    load s .r10 (s.regs.rcx+288) 7) := rfl
@[simp] theorem observe24 (s : Cpu) : observationAt s 24 =
    ⟨s.rip,7,some (s.regs.rcx+288,8),none⟩ := rfl
@[simp] theorem off24 : offsets[24]?.getD 0 = 118 := rfl
@[simp] theorem exec25 (s : Cpu) : effect 25 s = (
    store s (s.regs.rsp+80) s.regs.r10 5) := rfl
@[simp] theorem observe25 (s : Cpu) : observationAt s 25 =
    ⟨s.rip,5,none,some (s.regs.rsp+80,8)⟩ := rfl
@[simp] theorem off25 : offsets[25]?.getD 0 = 125 := rfl
@[simp] theorem exec26 (s : Cpu) : effect 26 s = (
    load s .r10 (s.regs.rsp+48) 5) := rfl
@[simp] theorem observe26 (s : Cpu) : observationAt s 26 =
    ⟨s.rip,5,some (s.regs.rsp+48,8),none⟩ := rfl
@[simp] theorem off26 : offsets[26]?.getD 0 = 130 := rfl
@[simp] theorem exec27 (s : Cpu) : effect 27 s = (
    store s (s.regs.rsp+96) s.regs.r10 5) := rfl
@[simp] theorem observe27 (s : Cpu) : observationAt s 27 =
    ⟨s.rip,5,none,some (s.regs.rsp+96,8)⟩ := rfl
@[simp] theorem off27 : offsets[27]?.getD 0 = 135 := rfl
@[simp] theorem exec28 (s : Cpu) : effect 28 s = (
    plus s .r10 s.regs.r10 1520 7) := rfl
@[simp] theorem observe28 (s : Cpu) : observationAt s 28 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off28 : offsets[28]?.getD 0 = 140 := rfl
@[simp] theorem exec29 (s : Cpu) : effect 29 s = (
    store s (s.regs.rsp+104) s.regs.r10 5) := rfl
@[simp] theorem observe29 (s : Cpu) : observationAt s 29 =
    ⟨s.rip,5,none,some (s.regs.rsp+104,8)⟩ := rfl
@[simp] theorem off29 : offsets[29]?.getD 0 = 147 := rfl
@[simp] theorem exec30 (s : Cpu) : effect 30 s = (
    load s .r10 (s.regs.r8+1528) 7) := rfl
@[simp] theorem observe30 (s : Cpu) : observationAt s 30 =
    ⟨s.rip,7,some (s.regs.r8+1528,8),none⟩ := rfl
@[simp] theorem off30 : offsets[30]?.getD 0 = 152 := rfl
@[simp] theorem exec31 (s : Cpu) : effect 31 s = (
    store s (s.regs.rsp+176) s.regs.r10 8) := rfl
@[simp] theorem observe31 (s : Cpu) : observationAt s 31 =
    ⟨s.rip,8,none,some (s.regs.rsp+176,8)⟩ := rfl
@[simp] theorem off31 : offsets[31]?.getD 0 = 159 := rfl
@[simp] theorem exec32 (s : Cpu) : effect 32 s = (
    load s .r10 (s.regs.r8+1544) 7) := rfl
@[simp] theorem observe32 (s : Cpu) : observationAt s 32 =
    ⟨s.rip,7,some (s.regs.r8+1544,8),none⟩ := rfl
@[simp] theorem off32 : offsets[32]?.getD 0 = 167 := rfl
@[simp] theorem exec33 (s : Cpu) : effect 33 s = (
    store s (s.regs.rsp+184) s.regs.r10 8) := rfl
@[simp] theorem observe33 (s : Cpu) : observationAt s 33 =
    ⟨s.rip,8,none,some (s.regs.rsp+184,8)⟩ := rfl
@[simp] theorem off33 : offsets[33]?.getD 0 = 174 := rfl
@[simp] theorem exec34 (s : Cpu) : effect 34 s = (
    load s .r10 (s.regs.r8+1464) 7) := rfl
@[simp] theorem observe34 (s : Cpu) : observationAt s 34 =
    ⟨s.rip,7,some (s.regs.r8+1464,8),none⟩ := rfl
@[simp] theorem off34 : offsets[34]?.getD 0 = 182 := rfl
@[simp] theorem exec35 (s : Cpu) : effect 35 s = (
    store s (s.regs.rsp+192) s.regs.r10 8) := rfl
@[simp] theorem observe35 (s : Cpu) : observationAt s 35 =
    ⟨s.rip,8,none,some (s.regs.rsp+192,8)⟩ := rfl
@[simp] theorem off35 : offsets[35]?.getD 0 = 189 := rfl
@[simp] theorem exec36 (s : Cpu) : effect 36 s = (
    load s .r10 (s.regs.rcx+24) 4) := rfl
@[simp] theorem observe36 (s : Cpu) : observationAt s 36 =
    ⟨s.rip,4,some (s.regs.rcx+24,8),none⟩ := rfl
@[simp] theorem off36 : offsets[36]?.getD 0 = 197 := rfl
@[simp] theorem exec37 (s : Cpu) : effect 37 s = (
    store s (s.regs.rsp+128) s.regs.r10 8) := rfl
@[simp] theorem observe37 (s : Cpu) : observationAt s 37 =
    ⟨s.rip,8,none,some (s.regs.rsp+128,8)⟩ := rfl
@[simp] theorem off37 : offsets[37]?.getD 0 = 201 := rfl
@[simp] theorem exec38 (s : Cpu) : effect 38 s = (
    load s .r10 (s.regs.rcx+96) 4) := rfl
@[simp] theorem observe38 (s : Cpu) : observationAt s 38 =
    ⟨s.rip,4,some (s.regs.rcx+96,8),none⟩ := rfl
@[simp] theorem off38 : offsets[38]?.getD 0 = 209 := rfl
@[simp] theorem exec39 (s : Cpu) : effect 39 s = (
    store s (s.regs.rsp+136) s.regs.r10 8) := rfl
@[simp] theorem observe39 (s : Cpu) : observationAt s 39 =
    ⟨s.rip,8,none,some (s.regs.rsp+136,8)⟩ := rfl
@[simp] theorem off39 : offsets[39]?.getD 0 = 213 := rfl
@[simp] theorem exec40 (s : Cpu) : effect 40 s = (
    load s .r10 (s.regs.rcx+104) 4) := rfl
@[simp] theorem observe40 (s : Cpu) : observationAt s 40 =
    ⟨s.rip,4,some (s.regs.rcx+104,8),none⟩ := rfl
@[simp] theorem off40 : offsets[40]?.getD 0 = 221 := rfl
@[simp] theorem exec41 (s : Cpu) : effect 41 s = (
    store s (s.regs.rsp+144) s.regs.r10 8) := rfl
@[simp] theorem observe41 (s : Cpu) : observationAt s 41 =
    ⟨s.rip,8,none,some (s.regs.rsp+144,8)⟩ := rfl
@[simp] theorem off41 : offsets[41]?.getD 0 = 225 := rfl
@[simp] theorem exec42 (s : Cpu) : effect 42 s = (
    load s .r10 s.regs.rcx 3) := rfl
@[simp] theorem observe42 (s : Cpu) : observationAt s 42 =
    ⟨s.rip,3,some (s.regs.rcx,8),none⟩ := rfl
@[simp] theorem off42 : offsets[42]?.getD 0 = 233 := rfl
@[simp] theorem exec43 (s : Cpu) : effect 43 s = (
    shiftLeft s .r10 s.regs.r10 32 4) := rfl
@[simp] theorem observe43 (s : Cpu) : observationAt s 43 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off43 : offsets[43]?.getD 0 = 236 := rfl
@[simp] theorem exec44 (s : Cpu) : effect 44 s = (
    load s .r11 (s.regs.rsp+88) 5) := rfl
@[simp] theorem observe44 (s : Cpu) : observationAt s 44 =
    ⟨s.rip,5,some (s.regs.rsp+88,8),none⟩ := rfl
@[simp] theorem off44 : offsets[44]?.getD 0 = 240 := rfl
@[simp] theorem exec45 (s : Cpu) : effect 45 s = (
    let v := s.regs.r11 ||| s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+3)) := rfl
@[simp] theorem observe45 (s : Cpu) : observationAt s 45 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off45 : offsets[45]?.getD 0 = 245 := rfl
@[simp] theorem exec46 (s : Cpu) : effect 46 s = (
    store s (s.regs.rsp+224) s.regs.r11 8) := rfl
@[simp] theorem observe46 (s : Cpu) : observationAt s 46 =
    ⟨s.rip,8,none,some (s.regs.rsp+224,8)⟩ := rfl
@[simp] theorem off46 : offsets[46]?.getD 0 = 248 := rfl
@[simp] theorem exec47 (s : Cpu) : effect 47 s = (
    shiftRight s .r10 s.regs.r10 32 4) := rfl
@[simp] theorem observe47 (s : Cpu) : observationAt s 47 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off47 : offsets[47]?.getD 0 = 256 := rfl
@[simp] theorem exec48 (s : Cpu) : effect 48 s = (
    store s (s.regs.rsp+152) s.regs.r10 8) := rfl
@[simp] theorem observe48 (s : Cpu) : observationAt s 48 =
    ⟨s.rip,8,none,some (s.regs.rsp+152,8)⟩ := rfl
@[simp] theorem off48 : offsets[48]?.getD 0 = 260 := rfl
@[simp] theorem exec49 (s : Cpu) : effect 49 s = (
    (s.setReg .q .r10 7).setRip (s.rip+7)) := rfl
@[simp] theorem observe49 (s : Cpu) : observationAt s 49 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off49 : offsets[49]?.getD 0 = 268 := rfl
@[simp] theorem exec50 (s : Cpu) : effect 50 s = (
    store s (s.regs.rsp+232) s.regs.r10 8) := rfl
@[simp] theorem observe50 (s : Cpu) : observationAt s 50 =
    ⟨s.rip,8,none,some (s.regs.rsp+232,8)⟩ := rfl
@[simp] theorem off50 : offsets[50]?.getD 0 = 275 := rfl
@[simp] theorem exec51 (s : Cpu) : effect 51 s = (
    (s.setReg .q .r10 18446744073709551615).setRip (s.rip+7)) := rfl
@[simp] theorem observe51 (s : Cpu) : observationAt s 51 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off51 : offsets[51]?.getD 0 = 283 := rfl
@[simp] theorem exec52 (s : Cpu) : effect 52 s = (
    store s (s.regs.rsp+168) s.regs.r10 8) := rfl
@[simp] theorem observe52 (s : Cpu) : observationAt s 52 =
    ⟨s.rip,8,none,some (s.regs.rsp+168,8)⟩ := rfl
@[simp] theorem off52 : offsets[52]?.getD 0 = 290 := rfl
@[simp] theorem exec53 (s : Cpu) : effect 53 s = (
    load s .r11 (s.regs.rcx+112) 4) := rfl
@[simp] theorem observe53 (s : Cpu) : observationAt s 53 =
    ⟨s.rip,4,some (s.regs.rcx+112,8),none⟩ := rfl
@[simp] theorem off53 : offsets[53]?.getD 0 = 298 := rfl
@[simp] theorem exec54 (s : Cpu) : effect 54 s = (
    store s (s.regs.rsp+160) s.regs.r11 8) := rfl
@[simp] theorem observe54 (s : Cpu) : observationAt s 54 =
    ⟨s.rip,8,none,some (s.regs.rsp+160,8)⟩ := rfl
@[simp] theorem off54 : offsets[54]?.getD 0 = 302 := rfl
@[simp] theorem exec55 (s : Cpu) : effect 55 s = (
    (s.setReg .q .r10 0).setRip (s.rip+7)) := rfl
@[simp] theorem observe55 (s : Cpu) : observationAt s 55 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off55 : offsets[55]?.getD 0 = 310 := rfl
@[simp] theorem exec56 (s : Cpu) : effect 56 s = (
    store s (s.regs.rsp+112) s.regs.r10 5) := rfl
@[simp] theorem observe56 (s : Cpu) : observationAt s 56 =
    ⟨s.rip,5,none,some (s.regs.rsp+112,8)⟩ := rfl
@[simp] theorem off56 : offsets[56]?.getD 0 = 317 := rfl
@[simp] theorem exec57 (s : Cpu) : effect 57 s = (
    (s.setFlags (Flags.sub .q s.regs.r11 18446744073709551615 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe57 (s : Cpu) : observationAt s 57 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off57 : offsets[57]?.getD 0 = 322 := rfl
@[simp] theorem exec58 (s : Cpu) : effect 58 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 23) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe58 (s : Cpu) : observationAt s 58 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off58 : offsets[58]?.getD 0 = 326 := rfl
@[simp] theorem target58 (s : Cpu) : destination 58 s = s.rip + 2 + 23 := rfl
@[simp] theorem exec59 (s : Cpu) : effect 59 s = (
    (s.setReg .q .r10 368).setRip (s.rip+7)) := rfl
@[simp] theorem observe59 (s : Cpu) : observationAt s 59 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off59 : offsets[59]?.getD 0 = 328 := rfl
@[simp] theorem exec60 (s : Cpu) : effect 60 s = (
    ShellSize.X86_64.multiplied s .r11 s.regs.r11 s.regs.r10 4) := rfl
@[simp] theorem observe60 (s : Cpu) : observationAt s 60 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off60 : offsets[60]?.getD 0 = 335 := rfl
@[simp] theorem exec61 (s : Cpu) : effect 61 s = (
    plus s .r11 s.regs.r11 s.regs.r9 3) := rfl
@[simp] theorem observe61 (s : Cpu) : observationAt s 61 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off61 : offsets[61]?.getD 0 = 339 := rfl
@[simp] theorem exec62 (s : Cpu) : effect 62 s = (
    plus s .r11 s.regs.r11 120 4) := rfl
@[simp] theorem observe62 (s : Cpu) : observationAt s 62 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off62 : offsets[62]?.getD 0 = 342 := rfl
@[simp] theorem exec63 (s : Cpu) : effect 63 s = (
    store s (s.regs.rsp+112) s.regs.r11 5) := rfl
@[simp] theorem observe63 (s : Cpu) : observationAt s 63 =
    ⟨s.rip,5,none,some (s.regs.rsp+112,8)⟩ := rfl
@[simp] theorem off63 : offsets[63]?.getD 0 = 346 := rfl
@[simp] theorem exec64 (s : Cpu) : effect 64 s = (
    (s.setReg .q .r10 0).setRip (s.rip+7)) := rfl
@[simp] theorem observe64 (s : Cpu) : observationAt s 64 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off64 : offsets[64]?.getD 0 = 351 := rfl
@[simp] theorem exec65 (s : Cpu) : effect 65 s = (
    store s (s.regs.rsp+120) s.regs.r10 5) := rfl
@[simp] theorem observe65 (s : Cpu) : observationAt s 65 =
    ⟨s.rip,5,none,some (s.regs.rsp+120,8)⟩ := rfl
@[simp] theorem off65 : offsets[65]?.getD 0 = 358 := rfl
@[simp] theorem exec66 (s : Cpu) : effect 66 s = (
    load s .r10 (s.regs.rcx+32) 4) := rfl
@[simp] theorem observe66 (s : Cpu) : observationAt s 66 =
    ⟨s.rip,4,some (s.regs.rcx+32,8),none⟩ := rfl
@[simp] theorem off66 : offsets[66]?.getD 0 = 363 := rfl
@[simp] theorem exec67 (s : Cpu) : effect 67 s = (
    ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)) := rfl
@[simp] theorem observe67 (s : Cpu) : observationAt s 67 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off67 : offsets[67]?.getD 0 = 367 := rfl
@[simp] theorem exec68 (s : Cpu) : effect 68 s = (
    (s.setFlags (Flags.sub .q s.regs.r10 2 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe68 (s : Cpu) : observationAt s 68 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off68 : offsets[68]?.getD 0 = 371 := rfl
@[simp] theorem exec69 (s : Cpu) : effect 69 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 75) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe69 (s : Cpu) : observationAt s 69 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off69 : offsets[69]?.getD 0 = 375 := rfl
@[simp] theorem target69 (s : Cpu) : destination 69 s = s.rip + 2 + 75 := rfl
@[simp] theorem exec70 (s : Cpu) : effect 70 s = (
    load s .r10 (s.regs.rcx+56) 4) := rfl
@[simp] theorem observe70 (s : Cpu) : observationAt s 70 =
    ⟨s.rip,4,some (s.regs.rcx+56,8),none⟩ := rfl
@[simp] theorem off70 : offsets[70]?.getD 0 = 377 := rfl
@[simp] theorem exec71 (s : Cpu) : effect 71 s = (
    (s.setFlags (Flags.sub .q s.regs.r10 18446744073709551615 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe71 (s : Cpu) : observationAt s 71 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off71 : offsets[71]?.getD 0 = 381 := rfl
@[simp] theorem exec72 (s : Cpu) : effect 72 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 65) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe72 (s : Cpu) : observationAt s 72 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off72 : offsets[72]?.getD 0 = 385 := rfl
@[simp] theorem target72 (s : Cpu) : destination 72 s = s.rip + 2 + 65 := rfl
@[simp] theorem exec73 (s : Cpu) : effect 73 s = (
    (s.setReg .q .r11 184).setRip (s.rip+7)) := rfl
@[simp] theorem observe73 (s : Cpu) : observationAt s 73 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off73 : offsets[73]?.getD 0 = 387 := rfl
@[simp] theorem exec74 (s : Cpu) : effect 74 s = (
    ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r11 4) := rfl
@[simp] theorem observe74 (s : Cpu) : observationAt s 74 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off74 : offsets[74]?.getD 0 = 394 := rfl
@[simp] theorem exec75 (s : Cpu) : effect 75 s = (
    load s .r11 (s.regs.rdi+1328) 7) := rfl
@[simp] theorem observe75 (s : Cpu) : observationAt s 75 =
    ⟨s.rip,7,some (s.regs.rdi+1328,8),none⟩ := rfl
@[simp] theorem off75 : offsets[75]?.getD 0 = 398 := rfl
@[simp] theorem exec76 (s : Cpu) : effect 76 s = (
    plus s .r10 s.regs.r10 s.regs.r11 3) := rfl
@[simp] theorem observe76 (s : Cpu) : observationAt s 76 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off76 : offsets[76]?.getD 0 = 405 := rfl
@[simp] theorem exec77 (s : Cpu) : effect 77 s = (
    store s (s.regs.rsp+120) s.regs.r10 5) := rfl
@[simp] theorem observe77 (s : Cpu) : observationAt s 77 =
    ⟨s.rip,5,none,some (s.regs.rsp+120,8)⟩ := rfl
@[simp] theorem off77 : offsets[77]?.getD 0 = 408 := rfl
@[simp] theorem exec78 (s : Cpu) : effect 78 s = (
    plus s .r10 s.regs.r10 s.regs.rdi 3) := rfl
@[simp] theorem observe78 (s : Cpu) : observationAt s 78 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off78 : offsets[78]?.getD 0 = 413 := rfl
@[simp] theorem exec79 (s : Cpu) : effect 79 s = (
    load s .r11 (s.regs.r10+80) 4) := rfl
@[simp] theorem observe79 (s : Cpu) : observationAt s 79 =
    ⟨s.rip,4,some (s.regs.r10+80,8),none⟩ := rfl
@[simp] theorem off79 : offsets[79]?.getD 0 = 416 := rfl
@[simp] theorem exec80 (s : Cpu) : effect 80 s = (
    store s (s.regs.rsp+200) s.regs.r11 8) := rfl
@[simp] theorem observe80 (s : Cpu) : observationAt s 80 =
    ⟨s.rip,8,none,some (s.regs.rsp+200,8)⟩ := rfl
@[simp] theorem off80 : offsets[80]?.getD 0 = 420 := rfl
@[simp] theorem exec81 (s : Cpu) : effect 81 s = (
    load s .r11 (s.regs.r10+88) 4) := rfl
@[simp] theorem observe81 (s : Cpu) : observationAt s 81 =
    ⟨s.rip,4,some (s.regs.r10+88,8),none⟩ := rfl
@[simp] theorem off81 : offsets[81]?.getD 0 = 428 := rfl
@[simp] theorem exec82 (s : Cpu) : effect 82 s = (
    store s (s.regs.rsp+208) s.regs.r11 8) := rfl
@[simp] theorem observe82 (s : Cpu) : observationAt s 82 =
    ⟨s.rip,8,none,some (s.regs.rsp+208,8)⟩ := rfl
@[simp] theorem off82 : offsets[82]?.getD 0 = 432 := rfl
@[simp] theorem exec83 (s : Cpu) : effect 83 s = (
    load s .r11 (s.regs.r10+72) 4) := rfl
@[simp] theorem observe83 (s : Cpu) : observationAt s 83 =
    ⟨s.rip,4,some (s.regs.r10+72,8),none⟩ := rfl
@[simp] theorem off83 : offsets[83]?.getD 0 = 440 := rfl
@[simp] theorem exec84 (s : Cpu) : effect 84 s = (
    store s (s.regs.rsp+216) s.regs.r11 8) := rfl
@[simp] theorem observe84 (s : Cpu) : observationAt s 84 =
    ⟨s.rip,8,none,some (s.regs.rsp+216,8)⟩ := rfl
@[simp] theorem off84 : offsets[84]?.getD 0 = 444 := rfl
@[simp] theorem exec85 (s : Cpu) : effect 85 s = (
    (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)) := rfl
@[simp] theorem observe85 (s : Cpu) : observationAt s 85 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off85 : offsets[85]?.getD 0 = 452 := rfl
@[simp] theorem exec86 (s : Cpu) : effect 86 s = (
    load s .rdx (s.regs.rsp+24) 5) := rfl
@[simp] theorem observe86 (s : Cpu) : observationAt s 86 =
    ⟨s.rip,5,some (s.regs.rsp+24,8),none⟩ := rfl
@[simp] theorem off86 : offsets[86]?.getD 0 = 457 := rfl
@[simp] theorem exec87 (s : Cpu) : effect 87 s = (
    callEffect (-4067) s) := rfl
@[simp] theorem observe87 (s : Cpu) : observationAt s 87 =
    ⟨s.rip,5,none,some (s.regs.rsp-8,8)⟩ := rfl
@[simp] theorem off87 : offsets[87]?.getD 0 = 462 := rfl
@[simp] theorem target87 (s : Cpu) : destination 87 s = s.rip + 5 + (-4067) := rfl
@[simp] theorem exec88 (s : Cpu) : effect 88 s = (
    s.setRip (s.rip + 5 + (-430))) := rfl
@[simp] theorem observe88 (s : Cpu) : observationAt s 88 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off88 : offsets[88]?.getD 0 = 467 := rfl
@[simp] theorem target88 (s : Cpu) : destination 88 s = s.rip + 5 + (-430) := rfl
@[simp] theorem exec89 (s : Cpu) : effect 89 s = (
    load s .rcx (s.regs.r8+16) 4) := rfl
@[simp] theorem observe89 (s : Cpu) : observationAt s 89 =
    ⟨s.rip,4,some (s.regs.r8+16,8),none⟩ := rfl
@[simp] theorem off89 : offsets[89]?.getD 0 = 472 := rfl
@[simp] theorem exec90 (s : Cpu) : effect 90 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 18446744073709551615 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe90 (s : Cpu) : observationAt s 90 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off90 : offsets[90]?.getD 0 = 476 := rfl
@[simp] theorem exec91 (s : Cpu) : effect 91 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 329) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe91 (s : Cpu) : observationAt s 91 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off91 : offsets[91]?.getD 0 = 480 := rfl
@[simp] theorem target91 (s : Cpu) : destination 91 s = s.rip + 6 + 329 := rfl
@[simp] theorem exec92 (s : Cpu) : effect 92 s = (
    (s.setReg .q .r9 18446744073709551615).setRip (s.rip+7)) := rfl
@[simp] theorem observe92 (s : Cpu) : observationAt s 92 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off92 : offsets[92]?.getD 0 = 486 := rfl
@[simp] theorem exec93 (s : Cpu) : effect 93 s = (
    store s (s.regs.r8+16) s.regs.r9 4) := rfl
@[simp] theorem observe93 (s : Cpu) : observationAt s 93 =
    ⟨s.rip,4,none,some (s.regs.r8+16,8)⟩ := rfl
@[simp] theorem off93 : offsets[93]?.getD 0 = 493 := rfl
@[simp] theorem exec94 (s : Cpu) : effect 94 s = (
    store s (s.regs.rsp+64) s.regs.rcx 5) := rfl
@[simp] theorem observe94 (s : Cpu) : observationAt s 94 =
    ⟨s.rip,5,none,some (s.regs.rsp+64,8)⟩ := rfl
@[simp] theorem off94 : offsets[94]?.getD 0 = 497 := rfl
@[simp] theorem exec95 (s : Cpu) : effect 95 s = (
    load s .r10 (s.regs.rsp+48) 5) := rfl
@[simp] theorem observe95 (s : Cpu) : observationAt s 95 =
    ⟨s.rip,5,some (s.regs.rsp+48,8),none⟩ := rfl
@[simp] theorem off95 : offsets[95]?.getD 0 = 502 := rfl
@[simp] theorem exec96 (s : Cpu) : effect 96 s = (
    store s (s.regs.rsp+72) s.regs.r10 5) := rfl
@[simp] theorem observe96 (s : Cpu) : observationAt s 96 =
    ⟨s.rip,5,none,some (s.regs.rsp+72,8)⟩ := rfl
@[simp] theorem off96 : offsets[96]?.getD 0 = 507 := rfl
@[simp] theorem exec97 (s : Cpu) : effect 97 s = (
    (s.setReg .q .r9 184).setRip (s.rip+7)) := rfl
@[simp] theorem observe97 (s : Cpu) : observationAt s 97 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off97 : offsets[97]?.getD 0 = 512 := rfl
@[simp] theorem exec98 (s : Cpu) : effect 98 s = (
    ShellSize.X86_64.multiplied s .rcx s.regs.rcx s.regs.r9 4) := rfl
@[simp] theorem observe98 (s : Cpu) : observationAt s 98 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off98 : offsets[98]?.getD 0 = 519 := rfl
@[simp] theorem exec99 (s : Cpu) : effect 99 s = (
    load s .r9 (s.regs.rdi+1328) 7) := rfl
@[simp] theorem observe99 (s : Cpu) : observationAt s 99 =
    ⟨s.rip,7,some (s.regs.rdi+1328,8),none⟩ := rfl
@[simp] theorem off99 : offsets[99]?.getD 0 = 523 := rfl
@[simp] theorem exec100 (s : Cpu) : effect 100 s = (
    plus s .rcx s.regs.rcx s.regs.r9 3) := rfl
@[simp] theorem observe100 (s : Cpu) : observationAt s 100 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off100 : offsets[100]?.getD 0 = 530 := rfl
@[simp] theorem exec101 (s : Cpu) : effect 101 s = (
    plus s .rcx s.regs.rcx s.regs.rdi 3) := rfl
@[simp] theorem observe101 (s : Cpu) : observationAt s 101 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off101 : offsets[101]?.getD 0 = 533 := rfl
@[simp] theorem exec102 (s : Cpu) : effect 102 s = (
    store s (s.regs.rsp+56) s.regs.rcx 5) := rfl
@[simp] theorem observe102 (s : Cpu) : observationAt s 102 =
    ⟨s.rip,5,none,some (s.regs.rsp+56,8)⟩ := rfl
@[simp] theorem off102 : offsets[102]?.getD 0 = 536 := rfl
@[simp] theorem exec103 (s : Cpu) : effect 103 s = (
    load s .r9 (s.regs.rcx+8) 4) := rfl
@[simp] theorem observe103 (s : Cpu) : observationAt s 103 =
    ⟨s.rip,4,some (s.regs.rcx+8,8),none⟩ := rfl
@[simp] theorem off103 : offsets[103]?.getD 0 = 541 := rfl
@[simp] theorem exec104 (s : Cpu) : effect 104 s = (
    (s.setReg .q .r11 1680).setRip (s.rip+7)) := rfl
@[simp] theorem observe104 (s : Cpu) : observationAt s 104 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off104 : offsets[104]?.getD 0 = 545 := rfl
@[simp] theorem exec105 (s : Cpu) : effect 105 s = (
    ShellSize.X86_64.multiplied s .r9 s.regs.r9 s.regs.r11 4) := rfl
@[simp] theorem observe105 (s : Cpu) : observationAt s 105 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off105 : offsets[105]?.getD 0 = 552 := rfl
@[simp] theorem exec106 (s : Cpu) : effect 106 s = (
    load s .r11 (s.regs.rdi+1296) 7) := rfl
@[simp] theorem observe106 (s : Cpu) : observationAt s 106 =
    ⟨s.rip,7,some (s.regs.rdi+1296,8),none⟩ := rfl
@[simp] theorem off106 : offsets[106]?.getD 0 = 556 := rfl
@[simp] theorem exec107 (s : Cpu) : effect 107 s = (
    plus s .r9 s.regs.r9 s.regs.r11 3) := rfl
@[simp] theorem observe107 (s : Cpu) : observationAt s 107 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off107 : offsets[107]?.getD 0 = 563 := rfl
@[simp] theorem exec108 (s : Cpu) : effect 108 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.r10 s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe108 (s : Cpu) : observationAt s 108 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off108 : offsets[108]?.getD 0 = 566 := rfl
@[simp] theorem exec109 (s : Cpu) : effect 109 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 382) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe109 (s : Cpu) : observationAt s 109 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off109 : offsets[109]?.getD 0 = 569 := rfl
@[simp] theorem target109 (s : Cpu) : destination 109 s = s.rip + 6 + 382 := rfl
@[simp] theorem exec110 (s : Cpu) : effect 110 s = (
    (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)) := rfl
@[simp] theorem observe110 (s : Cpu) : observationAt s 110 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off110 : offsets[110]?.getD 0 = 575 := rfl
@[simp] theorem exec111 (s : Cpu) : effect 111 s = (
    (s.setReg .q .rdx (s.regs.rsp+80)).setRip (s.rip+5)) := rfl
@[simp] theorem observe111 (s : Cpu) : observationAt s 111 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off111 : offsets[111]?.getD 0 = 580 := rfl
@[simp] theorem exec112 (s : Cpu) : effect 112 s = (
    callEffect (-82830) s) := rfl
@[simp] theorem observe112 (s : Cpu) : observationAt s 112 =
    ⟨s.rip,5,none,some (s.regs.rsp-8,8)⟩ := rfl
@[simp] theorem off112 : offsets[112]?.getD 0 = 585 := rfl
@[simp] theorem target112 (s : Cpu) : destination 112 s = s.rip + 5 + (-82830) := rfl
@[simp] theorem exec113 (s : Cpu) : effect 113 s = (
    load s .rcx (s.regs.rsp+80) 5) := rfl
@[simp] theorem observe113 (s : Cpu) : observationAt s 113 =
    ⟨s.rip,5,some (s.regs.rsp+80,8),none⟩ := rfl
@[simp] theorem off113 : offsets[113]?.getD 0 = 590 := rfl
@[simp] theorem exec114 (s : Cpu) : effect 114 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe114 (s : Cpu) : observationAt s 114 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off114 : offsets[114]?.getD 0 = 595 := rfl
@[simp] theorem exec115 (s : Cpu) : effect 115 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 114) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe115 (s : Cpu) : observationAt s 115 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off115 : offsets[115]?.getD 0 = 599 := rfl
@[simp] theorem target115 (s : Cpu) : destination 115 s = s.rip + 2 + 114 := rfl
@[simp] theorem exec116 (s : Cpu) : effect 116 s = (
    load s .rdi (s.regs.rsp+16) 5) := rfl
@[simp] theorem observe116 (s : Cpu) : observationAt s 116 =
    ⟨s.rip,5,some (s.regs.rsp+16,8),none⟩ := rfl
@[simp] theorem off116 : offsets[116]?.getD 0 = 601 := rfl
@[simp] theorem exec117 (s : Cpu) : effect 117 s = (
    load s .r8 (s.regs.rsp+56) 5) := rfl
@[simp] theorem observe117 (s : Cpu) : observationAt s 117 =
    ⟨s.rip,5,some (s.regs.rsp+56,8),none⟩ := rfl
@[simp] theorem off117 : offsets[117]?.getD 0 = 606 := rfl
@[simp] theorem exec118 (s : Cpu) : effect 118 s = (
    load s .r9 (s.regs.rdi+1296) 7) := rfl
@[simp] theorem observe118 (s : Cpu) : observationAt s 118 =
    ⟨s.rip,7,some (s.regs.rdi+1296,8),none⟩ := rfl
@[simp] theorem off118 : offsets[118]?.getD 0 = 611 := rfl
@[simp] theorem exec119 (s : Cpu) : effect 119 s = (
    (s.setReg .q .r10 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe119 (s : Cpu) : observationAt s 119 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off119 : offsets[119]?.getD 0 = 618 := rfl
@[simp] theorem exec120 (s : Cpu) : effect 120 s = (
    ((s.setFlags (Flags.sub .q s.regs.r10 s.regs.r9 s.flags)).setReg .q .r10 (s.regs.r10-s.regs.r9)).setRip (s.rip+3)) := rfl
@[simp] theorem observe120 (s : Cpu) : observationAt s 120 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off120 : offsets[120]?.getD 0 = 621 := rfl
@[simp] theorem exec121 (s : Cpu) : effect 121 s = (
    (s.setReg .q .r9 7280992178).setRip (s.rip+10)) := rfl
@[simp] theorem observe121 (s : Cpu) : observationAt s 121 =
    ⟨s.rip,10,none,none⟩ := rfl
@[simp] theorem off121 : offsets[121]?.getD 0 = 624 := rfl
@[simp] theorem exec122 (s : Cpu) : effect 122 s = (
    ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r9 4) := rfl
@[simp] theorem observe122 (s : Cpu) : observationAt s 122 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off122 : offsets[122]?.getD 0 = 634 := rfl
@[simp] theorem exec123 (s : Cpu) : effect 123 s = (
    shiftLeft s .r10 s.regs.r10 27 4) := rfl
@[simp] theorem observe123 (s : Cpu) : observationAt s 123 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off123 : offsets[123]?.getD 0 = 638 := rfl
@[simp] theorem exec124 (s : Cpu) : effect 124 s = (
    shiftRight s .r10 s.regs.r10 32 4) := rfl
@[simp] theorem observe124 (s : Cpu) : observationAt s 124 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off124 : offsets[124]?.getD 0 = 642 := rfl
@[simp] theorem exec125 (s : Cpu) : effect 125 s = (
    store s (s.regs.r8+8) s.regs.r10 4) := rfl
@[simp] theorem observe125 (s : Cpu) : observationAt s 125 =
    ⟨s.rip,4,none,some (s.regs.r8+8,8)⟩ := rfl
@[simp] theorem off125 : offsets[125]?.getD 0 = 646 := rfl
@[simp] theorem exec126 (s : Cpu) : effect 126 s = (
    plus s .rcx s.regs.rcx s.regs.rdi 3) := rfl
@[simp] theorem observe126 (s : Cpu) : observationAt s 126 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off126 : offsets[126]?.getD 0 = 650 := rfl
@[simp] theorem exec127 (s : Cpu) : effect 127 s = (
    load s .r9 (s.regs.rcx+8) 4) := rfl
@[simp] theorem observe127 (s : Cpu) : observationAt s 127 =
    ⟨s.rip,4,some (s.regs.rcx+8,8),none⟩ := rfl
@[simp] theorem off127 : offsets[127]?.getD 0 = 653 := rfl
@[simp] theorem exec128 (s : Cpu) : effect 128 s = (
    let v := s.regs.r9 &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)) := rfl
@[simp] theorem observe128 (s : Cpu) : observationAt s 128 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off128 : offsets[128]?.getD 0 = 657 := rfl
@[simp] theorem exec129 (s : Cpu) : effect 129 s = (
    load s .r10 (s.regs.r8+72) 4) := rfl
@[simp] theorem observe129 (s : Cpu) : observationAt s 129 =
    ⟨s.rip,4,some (s.regs.r8+72,8),none⟩ := rfl
@[simp] theorem off129 : offsets[129]?.getD 0 = 661 := rfl
@[simp] theorem exec130 (s : Cpu) : effect 130 s = (
    let v := s.regs.r10 &&& 18446744073709551614
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)) := rfl
@[simp] theorem observe130 (s : Cpu) : observationAt s 130 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off130 : offsets[130]?.getD 0 = 665 := rfl
@[simp] theorem exec131 (s : Cpu) : effect 131 s = (
    let v := s.regs.r10 ||| s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+3)) := rfl
@[simp] theorem observe131 (s : Cpu) : observationAt s 131 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off131 : offsets[131]?.getD 0 = 669 := rfl
@[simp] theorem exec132 (s : Cpu) : effect 132 s = (
    store s (s.regs.r8+72) s.regs.r10 4) := rfl
@[simp] theorem observe132 (s : Cpu) : observationAt s 132 =
    ⟨s.rip,4,none,some (s.regs.r8+72,8)⟩ := rfl
@[simp] theorem off132 : offsets[132]?.getD 0 = 672 := rfl
@[simp] theorem exec133 (s : Cpu) : effect 133 s = (
    load s .r9 (s.regs.rcx+48) 4) := rfl
@[simp] theorem observe133 (s : Cpu) : observationAt s 133 =
    ⟨s.rip,4,some (s.regs.rcx+48,8),none⟩ := rfl
@[simp] theorem off133 : offsets[133]?.getD 0 = 676 := rfl
@[simp] theorem exec134 (s : Cpu) : effect 134 s = (
    store s (s.regs.r8+96) s.regs.r9 4) := rfl
@[simp] theorem observe134 (s : Cpu) : observationAt s 134 =
    ⟨s.rip,4,none,some (s.regs.r8+96,8)⟩ := rfl
@[simp] theorem off134 : offsets[134]?.getD 0 = 680 := rfl
@[simp] theorem exec135 (s : Cpu) : effect 135 s = (
    load s .r9 (s.regs.rcx+56) 4) := rfl
@[simp] theorem observe135 (s : Cpu) : observationAt s 135 =
    ⟨s.rip,4,some (s.regs.rcx+56,8),none⟩ := rfl
@[simp] theorem off135 : offsets[135]?.getD 0 = 684 := rfl
@[simp] theorem exec136 (s : Cpu) : effect 136 s = (
    store s (s.regs.r8+104) s.regs.r9 4) := rfl
@[simp] theorem observe136 (s : Cpu) : observationAt s 136 =
    ⟨s.rip,4,none,some (s.regs.r8+104,8)⟩ := rfl
@[simp] theorem off136 : offsets[136]?.getD 0 = 688 := rfl
@[simp] theorem exec137 (s : Cpu) : effect 137 s = (
    load s .r9 (s.regs.rcx+32) 4) := rfl
@[simp] theorem observe137 (s : Cpu) : observationAt s 137 =
    ⟨s.rip,4,some (s.regs.rcx+32,8),none⟩ := rfl
@[simp] theorem off137 : offsets[137]?.getD 0 = 692 := rfl
@[simp] theorem exec138 (s : Cpu) : effect 138 s = (
    store s (s.regs.r8+112) s.regs.r9 4) := rfl
@[simp] theorem observe138 (s : Cpu) : observationAt s 138 =
    ⟨s.rip,4,none,some (s.regs.r8+112,8)⟩ := rfl
@[simp] theorem off138 : offsets[138]?.getD 0 = 696 := rfl
@[simp] theorem exec139 (s : Cpu) : effect 139 s = (
    (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)) := rfl
@[simp] theorem observe139 (s : Cpu) : observationAt s 139 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off139 : offsets[139]?.getD 0 = 700 := rfl
@[simp] theorem exec140 (s : Cpu) : effect 140 s = (
    callEffect (-58470) s) := rfl
@[simp] theorem observe140 (s : Cpu) : observationAt s 140 =
    ⟨s.rip,5,none,some (s.regs.rsp-8,8)⟩ := rfl
@[simp] theorem off140 : offsets[140]?.getD 0 = 705 := rfl
@[simp] theorem target140 (s : Cpu) : destination 140 s = s.rip + 5 + (-58470) := rfl
@[simp] theorem exec141 (s : Cpu) : effect 141 s = (
    s.setRip (s.rip + 5 + 242)) := rfl
@[simp] theorem observe141 (s : Cpu) : observationAt s 141 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off141 : offsets[141]?.getD 0 = 710 := rfl
@[simp] theorem target141 (s : Cpu) : destination 141 s = s.rip + 5 + 242 := rfl
@[simp] theorem exec142 (s : Cpu) : effect 142 s = (
    load s .rdi (s.regs.rsp+16) 5) := rfl
@[simp] theorem observe142 (s : Cpu) : observationAt s 142 =
    ⟨s.rip,5,some (s.regs.rsp+16,8),none⟩ := rfl
@[simp] theorem off142 : offsets[142]?.getD 0 = 715 := rfl
@[simp] theorem exec143 (s : Cpu) : effect 143 s = (
    load s .rcx (s.regs.rsp+32) 5) := rfl
@[simp] theorem observe143 (s : Cpu) : observationAt s 143 =
    ⟨s.rip,5,some (s.regs.rsp+32,8),none⟩ := rfl
@[simp] theorem off143 : offsets[143]?.getD 0 = 720 := rfl
@[simp] theorem exec144 (s : Cpu) : effect 144 s = (
    store s (s.regs.rsp+72) s.regs.rcx 5) := rfl
@[simp] theorem observe144 (s : Cpu) : observationAt s 144 =
    ⟨s.rip,5,none,some (s.regs.rsp+72,8)⟩ := rfl
@[simp] theorem off144 : offsets[144]?.getD 0 = 725 := rfl
@[simp] theorem exec145 (s : Cpu) : effect 145 s = (
    load s .rcx (s.regs.rdi+1352) 7) := rfl
@[simp] theorem observe145 (s : Cpu) : observationAt s 145 =
    ⟨s.rip,7,some (s.regs.rdi+1352,8),none⟩ := rfl
@[simp] theorem off145 : offsets[145]?.getD 0 = 730 := rfl
@[simp] theorem exec146 (s : Cpu) : effect 146 s = (
    store s (s.regs.rsp+80) s.regs.rcx 5) := rfl
@[simp] theorem observe146 (s : Cpu) : observationAt s 146 =
    ⟨s.rip,5,none,some (s.regs.rsp+80,8)⟩ := rfl
@[simp] theorem off146 : offsets[146]?.getD 0 = 737 := rfl
@[simp] theorem exec147 (s : Cpu) : effect 147 s = (
    load s .r8 (s.regs.rsp+64) 5) := rfl
@[simp] theorem observe147 (s : Cpu) : observationAt s 147 =
    ⟨s.rip,5,some (s.regs.rsp+64,8),none⟩ := rfl
@[simp] theorem off147 : offsets[147]?.getD 0 = 742 := rfl
@[simp] theorem exec148 (s : Cpu) : effect 148 s = (
    ShellSize.X86_64.multiplied s .rcx s.regs.rcx s.regs.r8 4) := rfl
@[simp] theorem observe148 (s : Cpu) : observationAt s 148 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off148 : offsets[148]?.getD 0 = 747 := rfl
@[simp] theorem exec149 (s : Cpu) : effect 149 s = (
    shiftLeft s .rcx s.regs.rcx 6 4) := rfl
@[simp] theorem observe149 (s : Cpu) : observationAt s 149 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off149 : offsets[149]?.getD 0 = 751 := rfl
@[simp] theorem exec150 (s : Cpu) : effect 150 s = (
    load s .r8 (s.regs.rdi+1360) 7) := rfl
@[simp] theorem observe150 (s : Cpu) : observationAt s 150 =
    ⟨s.rip,7,some (s.regs.rdi+1360,8),none⟩ := rfl
@[simp] theorem off150 : offsets[150]?.getD 0 = 755 := rfl
@[simp] theorem exec151 (s : Cpu) : effect 151 s = (
    plus s .rcx s.regs.rcx s.regs.r8 3) := rfl
@[simp] theorem observe151 (s : Cpu) : observationAt s 151 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off151 : offsets[151]?.getD 0 = 762 := rfl
@[simp] theorem exec152 (s : Cpu) : effect 152 s = (
    store s (s.regs.rsp+88) s.regs.rcx 5) := rfl
@[simp] theorem observe152 (s : Cpu) : observationAt s 152 =
    ⟨s.rip,5,none,some (s.regs.rsp+88,8)⟩ := rfl
@[simp] theorem off152 : offsets[152]?.getD 0 = 765 := rfl
@[simp] theorem exec153 (s : Cpu) : effect 153 s = (
    load s .r8 (s.regs.rdi+1344) 7) := rfl
@[simp] theorem observe153 (s : Cpu) : observationAt s 153 =
    ⟨s.rip,7,some (s.regs.rdi+1344,8),none⟩ := rfl
@[simp] theorem off153 : offsets[153]?.getD 0 = 770 := rfl
@[simp] theorem exec154 (s : Cpu) : effect 154 s = (
    store s (s.regs.rsp+96) s.regs.r8 5) := rfl
@[simp] theorem observe154 (s : Cpu) : observationAt s 154 =
    ⟨s.rip,5,none,some (s.regs.rsp+96,8)⟩ := rfl
@[simp] theorem off154 : offsets[154]?.getD 0 = 777 := rfl
@[simp] theorem exec155 (s : Cpu) : effect 155 s = (
    load s .r8 (s.regs.rsp+56) 5) := rfl
@[simp] theorem observe155 (s : Cpu) : observationAt s 155 =
    ⟨s.rip,5,some (s.regs.rsp+56,8),none⟩ := rfl
@[simp] theorem off155 : offsets[155]?.getD 0 = 782 := rfl
@[simp] theorem exec156 (s : Cpu) : effect 156 s = (
    ((s.setFlags (Flags.sub .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8-s.regs.rdi)).setRip (s.rip+3)) := rfl
@[simp] theorem observe156 (s : Cpu) : observationAt s 156 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off156 : offsets[156]?.getD 0 = 787 := rfl
@[simp] theorem exec157 (s : Cpu) : effect 157 s = (
    store s (s.regs.rsp+104) s.regs.r8 5) := rfl
@[simp] theorem observe157 (s : Cpu) : observationAt s 157 =
    ⟨s.rip,5,none,some (s.regs.rsp+104,8)⟩ := rfl
@[simp] theorem off157 : offsets[157]?.getD 0 = 790 := rfl
@[simp] theorem exec158 (s : Cpu) : effect 158 s = (
    (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)) := rfl
@[simp] theorem observe158 (s : Cpu) : observationAt s 158 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off158 : offsets[158]?.getD 0 = 795 := rfl
@[simp] theorem exec159 (s : Cpu) : effect 159 s = (
    load s .rdx (s.regs.rsp+24) 5) := rfl
@[simp] theorem observe159 (s : Cpu) : observationAt s 159 =
    ⟨s.rip,5,some (s.regs.rsp+24,8),none⟩ := rfl
@[simp] theorem off159 : offsets[159]?.getD 0 = 800 := rfl
@[simp] theorem exec160 (s : Cpu) : effect 160 s = (
    callEffect (-21242) s) := rfl
@[simp] theorem observe160 (s : Cpu) : observationAt s 160 =
    ⟨s.rip,5,none,some (s.regs.rsp-8,8)⟩ := rfl
@[simp] theorem off160 : offsets[160]?.getD 0 = 805 := rfl
@[simp] theorem target160 (s : Cpu) : destination 160 s = s.rip + 5 + (-21242) := rfl
@[simp] theorem exec161 (s : Cpu) : effect 161 s = (
    s.setRip (s.rip + 5 + 142)) := rfl
@[simp] theorem observe161 (s : Cpu) : observationAt s 161 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off161 : offsets[161]?.getD 0 = 810 := rfl
@[simp] theorem target161 (s : Cpu) : destination 161 s = s.rip + 5 + 142 := rfl
@[simp] theorem exec162 (s : Cpu) : effect 162 s = (
    load s .rcx (s.regs.r8+8) 4) := rfl
@[simp] theorem observe162 (s : Cpu) : observationAt s 162 =
    ⟨s.rip,4,some (s.regs.r8+8,8),none⟩ := rfl
@[simp] theorem off162 : offsets[162]?.getD 0 = 815 := rfl
@[simp] theorem exec163 (s : Cpu) : effect 163 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe163 (s : Cpu) : observationAt s 163 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off163 : offsets[163]?.getD 0 = 819 := rfl
@[simp] theorem exec164 (s : Cpu) : effect 164 s = (
    let v := s.regs.r9 &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)) := rfl
@[simp] theorem observe164 (s : Cpu) : observationAt s 164 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off164 : offsets[164]?.getD 0 = 822 := rfl
@[simp] theorem exec165 (s : Cpu) : effect 165 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe165 (s : Cpu) : observationAt s 165 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off165 : offsets[165]?.getD 0 = 826 := rfl
@[simp] theorem exec166 (s : Cpu) : effect 166 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 125) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe166 (s : Cpu) : observationAt s 166 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off166 : offsets[166]?.getD 0 = 830 := rfl
@[simp] theorem target166 (s : Cpu) : destination 166 s = s.rip + 2 + 125 := rfl
@[simp] theorem exec167 (s : Cpu) : effect 167 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe167 (s : Cpu) : observationAt s 167 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off167 : offsets[167]?.getD 0 = 832 := rfl
@[simp] theorem exec168 (s : Cpu) : effect 168 s = (
    let v := s.regs.r9 &&& 256
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+7)) := rfl
@[simp] theorem observe168 (s : Cpu) : observationAt s 168 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off168 : offsets[168]?.getD 0 = 835 := rfl
@[simp] theorem exec169 (s : Cpu) : effect 169 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe169 (s : Cpu) : observationAt s 169 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off169 : offsets[169]?.getD 0 = 842 := rfl
@[simp] theorem exec170 (s : Cpu) : effect 170 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 109) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe170 (s : Cpu) : observationAt s 170 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off170 : offsets[170]?.getD 0 = 846 := rfl
@[simp] theorem target170 (s : Cpu) : destination 170 s = s.rip + 2 + 109 := rfl
@[simp] theorem exec171 (s : Cpu) : effect 171 s = (
    let v := s.regs.rcx ||| 256
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rcx v).setRip (s.rip+7)) := rfl
@[simp] theorem observe171 (s : Cpu) : observationAt s 171 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off171 : offsets[171]?.getD 0 = 848 := rfl
@[simp] theorem exec172 (s : Cpu) : effect 172 s = (
    store s (s.regs.r8+8) s.regs.rcx 4) := rfl
@[simp] theorem observe172 (s : Cpu) : observationAt s 172 =
    ⟨s.rip,4,none,some (s.regs.r8+8,8)⟩ := rfl
@[simp] theorem off172 : offsets[172]?.getD 0 = 855 := rfl
@[simp] theorem exec173 (s : Cpu) : effect 173 s = (
    (s.setReg .q .r9 32).setRip (s.rip+7)) := rfl
@[simp] theorem observe173 (s : Cpu) : observationAt s 173 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off173 : offsets[173]?.getD 0 = 859 := rfl
@[simp] theorem exec174 (s : Cpu) : effect 174 s = (
    store s (s.regs.rsp+64) s.regs.r9 5) := rfl
@[simp] theorem observe174 (s : Cpu) : observationAt s 174 =
    ⟨s.rip,5,none,some (s.regs.rsp+64,8)⟩ := rfl
@[simp] theorem off174 : offsets[174]?.getD 0 = 866 := rfl
@[simp] theorem exec175 (s : Cpu) : effect 175 s = (
    (s.setReg .q .r9 9).setRip (s.rip+7)) := rfl
@[simp] theorem observe175 (s : Cpu) : observationAt s 175 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off175 : offsets[175]?.getD 0 = 871 := rfl
@[simp] theorem exec176 (s : Cpu) : effect 176 s = (
    store s (s.regs.rsp+72) s.regs.r9 5) := rfl
@[simp] theorem observe176 (s : Cpu) : observationAt s 176 =
    ⟨s.rip,5,none,some (s.regs.rsp+72,8)⟩ := rfl
@[simp] theorem off176 : offsets[176]?.getD 0 = 878 := rfl
@[simp] theorem exec177 (s : Cpu) : effect 177 s = (
    load s .rdi (s.regs.rsp+24) 5) := rfl
@[simp] theorem observe177 (s : Cpu) : observationAt s 177 =
    ⟨s.rip,5,some (s.regs.rsp+24,8),none⟩ := rfl
@[simp] theorem off177 : offsets[177]?.getD 0 = 883 := rfl
@[simp] theorem exec178 (s : Cpu) : effect 178 s = (
    (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)) := rfl
@[simp] theorem observe178 (s : Cpu) : observationAt s 178 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off178 : offsets[178]?.getD 0 = 888 := rfl
@[simp] theorem exec179 (s : Cpu) : effect 179 s = (
    callEffect (-114146) s) := rfl
@[simp] theorem observe179 (s : Cpu) : observationAt s 179 =
    ⟨s.rip,5,none,some (s.regs.rsp-8,8)⟩ := rfl
@[simp] theorem off179 : offsets[179]?.getD 0 = 893 := rfl
@[simp] theorem target179 (s : Cpu) : destination 179 s = s.rip + 5 + (-114146) := rfl
@[simp] theorem exec180 (s : Cpu) : effect 180 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe180 (s : Cpu) : observationAt s 180 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off180 : offsets[180]?.getD 0 = 898 := rfl
@[simp] theorem exec181 (s : Cpu) : effect 181 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 53) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe181 (s : Cpu) : observationAt s 181 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off181 : offsets[181]?.getD 0 = 902 := rfl
@[simp] theorem target181 (s : Cpu) : destination 181 s = s.rip + 2 + 53 := rfl
@[simp] theorem exec182 (s : Cpu) : effect 182 s = (
    load s .rcx (s.regs.rsp+24) 5) := rfl
@[simp] theorem observe182 (s : Cpu) : observationAt s 182 =
    ⟨s.rip,5,some (s.regs.rsp+24,8),none⟩ := rfl
@[simp] theorem off182 : offsets[182]?.getD 0 = 904 := rfl
@[simp] theorem exec183 (s : Cpu) : effect 183 s = (
    load s .r9 (s.regs.rcx+8) 4) := rfl
@[simp] theorem observe183 (s : Cpu) : observationAt s 183 =
    ⟨s.rip,4,some (s.regs.rcx+8,8),none⟩ := rfl
@[simp] theorem off183 : offsets[183]?.getD 0 = 909 := rfl
@[simp] theorem exec184 (s : Cpu) : effect 184 s = (
    load s .r10 (s.regs.rcx+16) 4) := rfl
@[simp] theorem observe184 (s : Cpu) : observationAt s 184 =
    ⟨s.rip,4,some (s.regs.rcx+16,8),none⟩ := rfl
@[simp] theorem off184 : offsets[184]?.getD 0 = 913 := rfl
@[simp] theorem exec185 (s : Cpu) : effect 185 s = (
    plus s .rcx s.regs.rcx s.regs.r9 3) := rfl
@[simp] theorem observe185 (s : Cpu) : observationAt s 185 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off185 : offsets[185]?.getD 0 = 917 := rfl
@[simp] theorem exec186 (s : Cpu) : effect 186 s = (
    plus s .rcx s.regs.rcx s.regs.r10 3) := rfl
@[simp] theorem observe186 (s : Cpu) : observationAt s 186 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off186 : offsets[186]?.getD 0 = 920 := rfl
@[simp] theorem exec187 (s : Cpu) : effect 187 s = (
    ((s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setReg .q .rcx (s.regs.rcx-32)).setRip (s.rip+4)) := rfl
@[simp] theorem observe187 (s : Cpu) : observationAt s 187 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off187 : offsets[187]?.getD 0 = 923 := rfl
@[simp] theorem exec188 (s : Cpu) : effect 188 s = (
    load s .rdi (s.regs.rsp+16) 5) := rfl
@[simp] theorem observe188 (s : Cpu) : observationAt s 188 =
    ⟨s.rip,5,some (s.regs.rsp+16,8),none⟩ := rfl
@[simp] theorem off188 : offsets[188]?.getD 0 = 927 := rfl
@[simp] theorem exec189 (s : Cpu) : effect 189 s = (
    load s .r8 (s.regs.rsp+48) 5) := rfl
@[simp] theorem observe189 (s : Cpu) : observationAt s 189 =
    ⟨s.rip,5,some (s.regs.rsp+48,8),none⟩ := rfl
@[simp] theorem off189 : offsets[189]?.getD 0 = 932 := rfl
@[simp] theorem exec190 (s : Cpu) : effect 190 s = (
    plus s .r8 s.regs.r8 s.regs.rdi 3) := rfl
@[simp] theorem observe190 (s : Cpu) : observationAt s 190 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off190 : offsets[190]?.getD 0 = 937 := rfl
@[simp] theorem exec191 (s : Cpu) : effect 191 s = (
    load s .r9 (s.regs.r8+24) 4) := rfl
@[simp] theorem observe191 (s : Cpu) : observationAt s 191 =
    ⟨s.rip,4,some (s.regs.r8+24,8),none⟩ := rfl
@[simp] theorem off191 : offsets[191]?.getD 0 = 940 := rfl
@[simp] theorem exec192 (s : Cpu) : effect 192 s = (
    store s (s.regs.rcx+16) s.regs.r9 4) := rfl
@[simp] theorem observe192 (s : Cpu) : observationAt s 192 =
    ⟨s.rip,4,none,some (s.regs.rcx+16,8)⟩ := rfl
@[simp] theorem off192 : offsets[192]?.getD 0 = 944 := rfl
@[simp] theorem exec193 (s : Cpu) : effect 193 s = (
    load s .r9 (s.regs.rsp+40) 5) := rfl
@[simp] theorem observe193 (s : Cpu) : observationAt s 193 =
    ⟨s.rip,5,some (s.regs.rsp+40,8),none⟩ := rfl
@[simp] theorem off193 : offsets[193]?.getD 0 = 948 := rfl
@[simp] theorem exec194 (s : Cpu) : effect 194 s = (
    store s (s.regs.rcx+24) s.regs.r9 4) := rfl
@[simp] theorem observe194 (s : Cpu) : observationAt s 194 =
    ⟨s.rip,4,none,some (s.regs.rcx+24,8)⟩ := rfl
@[simp] theorem off194 : offsets[194]?.getD 0 = 953 := rfl
@[simp] theorem exec195 (s : Cpu) : effect 195 s = (
    load s .rdi (s.regs.rsp+16) 5) := rfl
@[simp] theorem observe195 (s : Cpu) : observationAt s 195 =
    ⟨s.rip,5,some (s.regs.rsp+16,8),none⟩ := rfl
@[simp] theorem off195 : offsets[195]?.getD 0 = 957 := rfl
@[simp] theorem exec196 (s : Cpu) : effect 196 s = (
    load s .r8 (s.regs.rsp+48) 5) := rfl
@[simp] theorem observe196 (s : Cpu) : observationAt s 196 =
    ⟨s.rip,5,some (s.regs.rsp+48,8),none⟩ := rfl
@[simp] theorem off196 : offsets[196]?.getD 0 = 962 := rfl
@[simp] theorem exec197 (s : Cpu) : effect 197 s = (
    plus s .r8 s.regs.r8 s.regs.rdi 3) := rfl
@[simp] theorem observe197 (s : Cpu) : observationAt s 197 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off197 : offsets[197]?.getD 0 = 967 := rfl
@[simp] theorem exec198 (s : Cpu) : effect 198 s = (
    load s .r9 (s.regs.r8+128) 7) := rfl
@[simp] theorem observe198 (s : Cpu) : observationAt s 198 =
    ⟨s.rip,7,some (s.regs.r8+128,8),none⟩ := rfl
@[simp] theorem off198 : offsets[198]?.getD 0 = 970 := rfl
@[simp] theorem exec199 (s : Cpu) : effect 199 s = (
    store s (s.regs.rsp+64) s.regs.r9 5) := rfl
@[simp] theorem observe199 (s : Cpu) : observationAt s 199 =
    ⟨s.rip,5,none,some (s.regs.rsp+64,8)⟩ := rfl
@[simp] theorem off199 : offsets[199]?.getD 0 = 977 := rfl
@[simp] theorem exec200 (s : Cpu) : effect 200 s = (
    (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)) := rfl
@[simp] theorem observe200 (s : Cpu) : observationAt s 200 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off200 : offsets[200]?.getD 0 = 982 := rfl
@[simp] theorem exec201 (s : Cpu) : effect 201 s = (
    callEffect (-115184) s) := rfl
@[simp] theorem observe201 (s : Cpu) : observationAt s 201 =
    ⟨s.rip,5,none,some (s.regs.rsp-8,8)⟩ := rfl
@[simp] theorem off201 : offsets[201]?.getD 0 = 987 := rfl
@[simp] theorem target201 (s : Cpu) : destination 201 s = s.rip + 5 + (-115184) := rfl
@[simp] theorem exec202 (s : Cpu) : effect 202 s = (
    load s .rdi (s.regs.rsp+16) 5) := rfl
@[simp] theorem observe202 (s : Cpu) : observationAt s 202 =
    ⟨s.rip,5,some (s.regs.rsp+16,8),none⟩ := rfl
@[simp] theorem off202 : offsets[202]?.getD 0 = 992 := rfl
@[simp] theorem exec203 (s : Cpu) : effect 203 s = (
    load s .r8 (s.regs.rsp+48) 5) := rfl
@[simp] theorem observe203 (s : Cpu) : observationAt s 203 =
    ⟨s.rip,5,some (s.regs.rsp+48,8),none⟩ := rfl
@[simp] theorem off203 : offsets[203]?.getD 0 = 997 := rfl
@[simp] theorem exec204 (s : Cpu) : effect 204 s = (
    plus s .r8 s.regs.r8 s.regs.rdi 3) := rfl
@[simp] theorem observe204 (s : Cpu) : observationAt s 204 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off204 : offsets[204]?.getD 0 = 1002 := rfl
@[simp] theorem exec205 (s : Cpu) : effect 205 s = (
    (s.setReg .q .r9 0).setRip (s.rip+7)) := rfl
@[simp] theorem observe205 (s : Cpu) : observationAt s 205 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off205 : offsets[205]?.getD 0 = 1005 := rfl
@[simp] theorem exec206 (s : Cpu) : effect 206 s = (
    store s (s.regs.r8+128) s.regs.r9 7) := rfl
@[simp] theorem observe206 (s : Cpu) : observationAt s 206 =
    ⟨s.rip,7,none,some (s.regs.r8+128,8)⟩ := rfl
@[simp] theorem off206 : offsets[206]?.getD 0 = 1012 := rfl
@[simp] theorem exec207 (s : Cpu) : effect 207 s = (
    store s (s.regs.r8+136) s.regs.r9 7) := rfl
@[simp] theorem observe207 (s : Cpu) : observationAt s 207 =
    ⟨s.rip,7,none,some (s.regs.r8+136,8)⟩ := rfl
@[simp] theorem off207 : offsets[207]?.getD 0 = 1019 := rfl
@[simp] theorem exec208 (s : Cpu) : effect 208 s = (
    store s (s.regs.r8+152) s.regs.r9 7) := rfl
@[simp] theorem observe208 (s : Cpu) : observationAt s 208 =
    ⟨s.rip,7,none,some (s.regs.r8+152,8)⟩ := rfl
@[simp] theorem off208 : offsets[208]?.getD 0 = 1026 := rfl
@[simp] theorem exec209 (s : Cpu) : effect 209 s = (
    store s (s.regs.r8+1624) s.regs.r9 7) := rfl
@[simp] theorem observe209 (s : Cpu) : observationAt s 209 =
    ⟨s.rip,7,none,some (s.regs.r8+1624,8)⟩ := rfl
@[simp] theorem off209 : offsets[209]?.getD 0 = 1033 := rfl
@[simp] theorem exec210 (s : Cpu) : effect 210 s = (
    (s.setReg .q .rax 0).setRip (s.rip+7)) := rfl
@[simp] theorem observe210 (s : Cpu) : observationAt s 210 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off210 : offsets[210]?.getD 0 = 1040 := rfl
@[simp] theorem exec211 (s : Cpu) : effect 211 s = (
    plus s .rsp s.regs.rsp 248 7) := rfl
@[simp] theorem observe211 (s : Cpu) : observationAt s 211 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off211 : offsets[211]?.getD 0 = 1047 := rfl

end Libp2p.ConnTeardown.X86_64
