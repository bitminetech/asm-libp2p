import Proofs.CheckEventX86_64Progress

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

@[simp] theorem exec0 (s : Cpu) : effect 0 s = (
    ((s.setFlags (Flags.sub .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp-8)).setRip (s.rip+4)) := rfl
@[simp] theorem observe0 (s : Cpu) : observationAt s 0 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off0 : offsets[0]! = 0 := rfl
@[simp] theorem exec1 (s : Cpu) : effect 1 s = (
    load s .rax s.regs.rsi 3) := rfl
@[simp] theorem observe1 (s : Cpu) : observationAt s 1 =
    ⟨s.rip,3,some (s.regs.rsi,8),none⟩ := rfl
@[simp] theorem off1 : offsets[1]! = 4 := rfl
@[simp] theorem exec2 (s : Cpu) : effect 2 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 16 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe2 (s : Cpu) : observationAt s 2 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off2 : offsets[2]! = 7 := rfl
@[simp] theorem exec3 (s : Cpu) : effect 3 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1332) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe3 (s : Cpu) : observationAt s 3 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off3 : offsets[3]! = 11 := rfl
@[simp] theorem target3 (s : Cpu) : destination 3 s = s.rip + 6 + 1332 := rfl
@[simp] theorem exec4 (s : Cpu) : effect 4 s = (
    load s .rcx s.regs.rdi 3) := rfl
@[simp] theorem observe4 (s : Cpu) : observationAt s 4 =
    ⟨s.rip,3,some (s.regs.rdi,8),none⟩ := rfl
@[simp] theorem off4 : offsets[4]! = 17 := rfl
@[simp] theorem exec5 (s : Cpu) : effect 5 s = (
    (s.setFlags (Flags.sub .q s.regs.rax s.regs.rcx s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe5 (s : Cpu) : observationAt s 5 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off5 : offsets[5]! = 20 := rfl
@[simp] theorem exec6 (s : Cpu) : effect 6 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1320) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe6 (s : Cpu) : observationAt s 6 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off6 : offsets[6]! = 23 := rfl
@[simp] theorem target6 (s : Cpu) : destination 6 s = s.rip + 6 + 1320 := rfl
@[simp] theorem exec7 (s : Cpu) : effect 7 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 24 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe7 (s : Cpu) : observationAt s 7 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off7 : offsets[7]! = 29 := rfl
@[simp] theorem exec8 (s : Cpu) : effect 8 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1310) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe8 (s : Cpu) : observationAt s 8 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off8 : offsets[8]! = 33 := rfl
@[simp] theorem target8 (s : Cpu) : destination 8 s = s.rip + 6 + 1310 := rfl
@[simp] theorem exec9 (s : Cpu) : effect 9 s = (
    (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe9 (s : Cpu) : observationAt s 9 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off9 : offsets[9]! = 39 := rfl
@[simp] theorem exec10 (s : Cpu) : effect 10 s = (
    let v := s.regs.rax &&& 7
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rax v).setRip (s.rip+4)) := rfl
@[simp] theorem observe10 (s : Cpu) : observationAt s 10 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off10 : offsets[10]! = 42 := rfl
@[simp] theorem exec11 (s : Cpu) : effect 11 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe11 (s : Cpu) : observationAt s 11 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off11 : offsets[11]! = 46 := rfl
@[simp] theorem exec12 (s : Cpu) : effect 12 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 1293) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe12 (s : Cpu) : observationAt s 12 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off12 : offsets[12]! = 50 := rfl
@[simp] theorem target12 (s : Cpu) : destination 12 s = s.rip + 6 + 1293 := rfl
@[simp] theorem exec13 (s : Cpu) : effect 13 s = (
    load s .r8 (s.regs.rdi+8) 4) := rfl
@[simp] theorem observe13 (s : Cpu) : observationAt s 13 =
    ⟨s.rip,4,some (s.regs.rdi+8,8),none⟩ := rfl
@[simp] theorem off13 : offsets[13]! = 56 := rfl
@[simp] theorem exec14 (s : Cpu) : effect 14 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe14 (s : Cpu) : observationAt s 14 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off14 : offsets[14]! = 60 := rfl
@[simp] theorem exec15 (s : Cpu) : effect 15 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 15) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe15 (s : Cpu) : observationAt s 15 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off15 : offsets[15]! = 64 := rfl
@[simp] theorem target15 (s : Cpu) : destination 15 s = s.rip + 2 + 15 := rfl
@[simp] theorem exec16 (s : Cpu) : effect 16 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 56 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe16 (s : Cpu) : observationAt s 16 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off16 : offsets[16]! = 66 := rfl
@[simp] theorem exec17 (s : Cpu) : effect 17 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1273) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe17 (s : Cpu) : observationAt s 17 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off17 : offsets[17]! = 70 := rfl
@[simp] theorem target17 (s : Cpu) : destination 17 s = s.rip + 6 + 1273 := rfl
@[simp] theorem exec18 (s : Cpu) : effect 18 s = (
    s.setRip (s.rip + 5 + 1282)) := rfl
@[simp] theorem observe18 (s : Cpu) : observationAt s 18 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off18 : offsets[18]! = 76 := rfl
@[simp] theorem target18 (s : Cpu) : destination 18 s = s.rip + 5 + 1282 := rfl
@[simp] theorem exec19 (s : Cpu) : effect 19 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 2 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe19 (s : Cpu) : observationAt s 19 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off19 : offsets[19]! = 81 := rfl
@[simp] theorem exec20 (s : Cpu) : effect 20 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 5) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe20 (s : Cpu) : observationAt s 20 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off20 : offsets[20]! = 85 := rfl
@[simp] theorem target20 (s : Cpu) : destination 20 s = s.rip + 2 + 5 := rfl
@[simp] theorem exec21 (s : Cpu) : effect 21 s = (
    s.setRip (s.rip + 5 + 1264)) := rfl
@[simp] theorem observe21 (s : Cpu) : observationAt s 21 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off21 : offsets[21]! = 87 := rfl
@[simp] theorem target21 (s : Cpu) : destination 21 s = s.rip + 5 + 1264 := rfl
@[simp] theorem exec22 (s : Cpu) : effect 22 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 3 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe22 (s : Cpu) : observationAt s 22 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off22 : offsets[22]! = 92 := rfl
@[simp] theorem exec23 (s : Cpu) : effect 23 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 15) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe23 (s : Cpu) : observationAt s 23 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off23 : offsets[23]! = 96 := rfl
@[simp] theorem target23 (s : Cpu) : destination 23 s = s.rip + 2 + 15 := rfl
@[simp] theorem exec24 (s : Cpu) : effect 24 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe24 (s : Cpu) : observationAt s 24 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off24 : offsets[24]! = 98 := rfl
@[simp] theorem exec25 (s : Cpu) : effect 25 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1241) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe25 (s : Cpu) : observationAt s 25 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off25 : offsets[25]! = 102 := rfl
@[simp] theorem target25 (s : Cpu) : destination 25 s = s.rip + 6 + 1241 := rfl
@[simp] theorem exec26 (s : Cpu) : effect 26 s = (
    s.setRip (s.rip + 5 + 1243)) := rfl
@[simp] theorem observe26 (s : Cpu) : observationAt s 26 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off26 : offsets[26]! = 108 := rfl
@[simp] theorem target26 (s : Cpu) : destination 26 s = s.rip + 5 + 1243 := rfl
@[simp] theorem exec27 (s : Cpu) : effect 27 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 4 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe27 (s : Cpu) : observationAt s 27 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off27 : offsets[27]! = 113 := rfl
@[simp] theorem exec28 (s : Cpu) : effect 28 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 47) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe28 (s : Cpu) : observationAt s 28 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off28 : offsets[28]! = 117 := rfl
@[simp] theorem target28 (s : Cpu) : destination 28 s = s.rip + 2 + 47 := rfl
@[simp] theorem exec29 (s : Cpu) : effect 29 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe29 (s : Cpu) : observationAt s 29 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off29 : offsets[29]! = 119 := rfl
@[simp] theorem exec30 (s : Cpu) : effect 30 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1220) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe30 (s : Cpu) : observationAt s 30 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off30 : offsets[30]! = 123 := rfl
@[simp] theorem target30 (s : Cpu) : destination 30 s = s.rip + 6 + 1220 := rfl
@[simp] theorem exec31 (s : Cpu) : effect 31 s = (
    load s .rax (s.regs.rdi+24) 4) := rfl
@[simp] theorem observe31 (s : Cpu) : observationAt s 31 =
    ⟨s.rip,4,some (s.regs.rdi+24,8),none⟩ := rfl
@[simp] theorem off31 : offsets[31]! = 129 := rfl
@[simp] theorem exec32 (s : Cpu) : effect 32 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 65537 s.flags)).setRip (s.rip+6)) := rfl
@[simp] theorem observe32 (s : Cpu) : observationAt s 32 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off32 : offsets[32]! = 133 := rfl
@[simp] theorem exec33 (s : Cpu) : effect 33 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 1204) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe33 (s : Cpu) : observationAt s 33 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off33 : offsets[33]! = 139 := rfl
@[simp] theorem target33 (s : Cpu) : destination 33 s = s.rip + 6 + 1204 := rfl
@[simp] theorem exec34 (s : Cpu) : effect 34 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe34 (s : Cpu) : observationAt s 34 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off34 : offsets[34]! = 145 := rfl
@[simp] theorem exec35 (s : Cpu) : effect 35 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 32 s.flags)).setReg .q .r9 (s.regs.r9-32)).setRip (s.rip+4)) := rfl
@[simp] theorem observe35 (s : Cpu) : observationAt s 35 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off35 : offsets[35]! = 148 := rfl
@[simp] theorem exec36 (s : Cpu) : effect 36 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe36 (s : Cpu) : observationAt s 36 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off36 : offsets[36]! = 152 := rfl
@[simp] theorem exec37 (s : Cpu) : effect 37 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1188) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe37 (s : Cpu) : observationAt s 37 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off37 : offsets[37]! = 155 := rfl
@[simp] theorem target37 (s : Cpu) : destination 37 s = s.rip + 6 + 1188 := rfl
@[simp] theorem exec38 (s : Cpu) : effect 38 s = (
    s.setRip (s.rip + 5 + 1190)) := rfl
@[simp] theorem observe38 (s : Cpu) : observationAt s 38 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off38 : offsets[38]! = 161 := rfl
@[simp] theorem target38 (s : Cpu) : destination 38 s = s.rip + 5 + 1190 := rfl
@[simp] theorem exec39 (s : Cpu) : effect 39 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 5 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe39 (s : Cpu) : observationAt s 39 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off39 : offsets[39]! = 166 := rfl
@[simp] theorem exec40 (s : Cpu) : effect 40 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 15) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe40 (s : Cpu) : observationAt s 40 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off40 : offsets[40]! = 170 := rfl
@[simp] theorem target40 (s : Cpu) : destination 40 s = s.rip + 2 + 15 := rfl
@[simp] theorem exec41 (s : Cpu) : effect 41 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe41 (s : Cpu) : observationAt s 41 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off41 : offsets[41]! = 172 := rfl
@[simp] theorem exec42 (s : Cpu) : effect 42 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1167) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe42 (s : Cpu) : observationAt s 42 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off42 : offsets[42]! = 176 := rfl
@[simp] theorem target42 (s : Cpu) : destination 42 s = s.rip + 6 + 1167 := rfl
@[simp] theorem exec43 (s : Cpu) : effect 43 s = (
    s.setRip (s.rip + 5 + 1169)) := rfl
@[simp] theorem observe43 (s : Cpu) : observationAt s 43 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off43 : offsets[43]! = 182 := rfl
@[simp] theorem target43 (s : Cpu) : destination 43 s = s.rip + 5 + 1169 := rfl
@[simp] theorem exec44 (s : Cpu) : effect 44 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 6 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe44 (s : Cpu) : observationAt s 44 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off44 : offsets[44]! = 187 := rfl
@[simp] theorem exec45 (s : Cpu) : effect 45 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 15) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe45 (s : Cpu) : observationAt s 45 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off45 : offsets[45]! = 191 := rfl
@[simp] theorem target45 (s : Cpu) : destination 45 s = s.rip + 2 + 15 := rfl
@[simp] theorem exec46 (s : Cpu) : effect 46 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe46 (s : Cpu) : observationAt s 46 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off46 : offsets[46]! = 193 := rfl
@[simp] theorem exec47 (s : Cpu) : effect 47 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1146) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe47 (s : Cpu) : observationAt s 47 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off47 : offsets[47]! = 197 := rfl
@[simp] theorem target47 (s : Cpu) : destination 47 s = s.rip + 6 + 1146 := rfl
@[simp] theorem exec48 (s : Cpu) : effect 48 s = (
    s.setRip (s.rip + 5 + 1148)) := rfl
@[simp] theorem observe48 (s : Cpu) : observationAt s 48 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off48 : offsets[48]! = 203 := rfl
@[simp] theorem target48 (s : Cpu) : destination 48 s = s.rip + 5 + 1148 := rfl
@[simp] theorem exec49 (s : Cpu) : effect 49 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 7 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe49 (s : Cpu) : observationAt s 49 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off49 : offsets[49]! = 208 := rfl
@[simp] theorem exec50 (s : Cpu) : effect 50 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 69) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe50 (s : Cpu) : observationAt s 50 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off50 : offsets[50]! = 212 := rfl
@[simp] theorem target50 (s : Cpu) : destination 50 s = s.rip + 2 + 69 := rfl
@[simp] theorem exec51 (s : Cpu) : effect 51 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 128 s.flags)).setRip (s.rip+7)) := rfl
@[simp] theorem observe51 (s : Cpu) : observationAt s 51 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off51 : offsets[51]! = 214 := rfl
@[simp] theorem exec52 (s : Cpu) : effect 52 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1122) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe52 (s : Cpu) : observationAt s 52 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off52 : offsets[52]! = 221 := rfl
@[simp] theorem target52 (s : Cpu) : destination 52 s = s.rip + 6 + 1122 := rfl
@[simp] theorem exec53 (s : Cpu) : effect 53 s = (
    load s .rax (s.regs.rdi+56) 4) := rfl
@[simp] theorem observe53 (s : Cpu) : observationAt s 53 =
    ⟨s.rip,4,some (s.regs.rdi+56,8),none⟩ := rfl
@[simp] theorem off53 : offsets[53]! = 227 := rfl
@[simp] theorem exec54 (s : Cpu) : effect 54 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 49 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe54 (s : Cpu) : observationAt s 54 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off54 : offsets[54]! = 231 := rfl
@[simp] theorem exec55 (s : Cpu) : effect 55 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 1108) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe55 (s : Cpu) : observationAt s 55 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off55 : offsets[55]! = 235 := rfl
@[simp] theorem target55 (s : Cpu) : destination 55 s = s.rip + 6 + 1108 := rfl
@[simp] theorem exec56 (s : Cpu) : effect 56 s = (
    load s .rax (s.regs.rdi+112) 4) := rfl
@[simp] theorem observe56 (s : Cpu) : observationAt s 56 =
    ⟨s.rip,4,some (s.regs.rdi+112,8),none⟩ := rfl
@[simp] theorem off56 : offsets[56]! = 241 := rfl
@[simp] theorem exec57 (s : Cpu) : effect 57 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 2 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe57 (s : Cpu) : observationAt s 57 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off57 : offsets[57]! = 245 := rfl
@[simp] theorem exec58 (s : Cpu) : effect 58 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 1094) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe58 (s : Cpu) : observationAt s 58 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off58 : offsets[58]! = 249 := rfl
@[simp] theorem target58 (s : Cpu) : destination 58 s = s.rip + 6 + 1094 := rfl
@[simp] theorem exec59 (s : Cpu) : effect 59 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe59 (s : Cpu) : observationAt s 59 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off59 : offsets[59]! = 255 := rfl
@[simp] theorem exec60 (s : Cpu) : effect 60 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 17) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe60 (s : Cpu) : observationAt s 60 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off60 : offsets[60]! = 259 := rfl
@[simp] theorem target60 (s : Cpu) : destination 60 s = s.rip + 2 + 17 := rfl
@[simp] theorem exec61 (s : Cpu) : effect 61 s = (
    load s .rax (s.regs.rdx+1520) 7) := rfl
@[simp] theorem observe61 (s : Cpu) : observationAt s 61 =
    ⟨s.rip,7,some (s.regs.rdx+1520,8),none⟩ := rfl
@[simp] theorem off61 : offsets[61]! = 261 := rfl
@[simp] theorem exec62 (s : Cpu) : effect 62 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe62 (s : Cpu) : observationAt s 62 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off62 : offsets[62]! = 268 := rfl
@[simp] theorem exec63 (s : Cpu) : effect 63 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 1071) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe63 (s : Cpu) : observationAt s 63 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off63 : offsets[63]! = 272 := rfl
@[simp] theorem target63 (s : Cpu) : destination 63 s = s.rip + 6 + 1071 := rfl
@[simp] theorem exec64 (s : Cpu) : effect 64 s = (
    s.setRip (s.rip + 5 + 1080)) := rfl
@[simp] theorem observe64 (s : Cpu) : observationAt s 64 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off64 : offsets[64]! = 278 := rfl
@[simp] theorem target64 (s : Cpu) : destination 64 s = s.rip + 5 + 1080 := rfl
@[simp] theorem exec65 (s : Cpu) : effect 65 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 8 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe65 (s : Cpu) : observationAt s 65 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off65 : offsets[65]! = 283 := rfl
@[simp] theorem exec66 (s : Cpu) : effect 66 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 5) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe66 (s : Cpu) : observationAt s 66 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off66 : offsets[66]! = 287 := rfl
@[simp] theorem target66 (s : Cpu) : destination 66 s = s.rip + 2 + 5 := rfl
@[simp] theorem exec67 (s : Cpu) : effect 67 s = (
    s.setRip (s.rip + 5 + 1062)) := rfl
@[simp] theorem observe67 (s : Cpu) : observationAt s 67 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off67 : offsets[67]! = 289 := rfl
@[simp] theorem target67 (s : Cpu) : destination 67 s = s.rip + 5 + 1062 := rfl
@[simp] theorem exec68 (s : Cpu) : effect 68 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 9 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe68 (s : Cpu) : observationAt s 68 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off68 : offsets[68]! = 294 := rfl
@[simp] theorem exec69 (s : Cpu) : effect 69 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 150) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe69 (s : Cpu) : observationAt s 69 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off69 : offsets[69]! = 298 := rfl
@[simp] theorem target69 (s : Cpu) : destination 69 s = s.rip + 6 + 150 := rfl
@[simp] theorem exec70 (s : Cpu) : effect 70 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 40 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe70 (s : Cpu) : observationAt s 70 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off70 : offsets[70]! = 304 := rfl
@[simp] theorem exec71 (s : Cpu) : effect 71 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1035) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe71 (s : Cpu) : observationAt s 71 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off71 : offsets[71]! = 308 := rfl
@[simp] theorem target71 (s : Cpu) : destination 71 s = s.rip + 6 + 1035 := rfl
@[simp] theorem exec72 (s : Cpu) : effect 72 s = (
    load s .rax (s.regs.rdi+32) 4) := rfl
@[simp] theorem observe72 (s : Cpu) : observationAt s 72 =
    ⟨s.rip,4,some (s.regs.rdi+32,8),none⟩ := rfl
@[simp] theorem off72 : offsets[72]! = 314 := rfl
@[simp] theorem exec73 (s : Cpu) : effect 73 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe73 (s : Cpu) : observationAt s 73 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off73 : offsets[73]! = 318 := rfl
@[simp] theorem exec74 (s : Cpu) : effect 74 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1021) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe74 (s : Cpu) : observationAt s 74 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off74 : offsets[74]! = 322 := rfl
@[simp] theorem target74 (s : Cpu) : destination 74 s = s.rip + 6 + 1021 := rfl
@[simp] theorem exec75 (s : Cpu) : effect 75 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 5 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe75 (s : Cpu) : observationAt s 75 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off75 : offsets[75]! = 328 := rfl
@[simp] theorem exec76 (s : Cpu) : effect 76 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 1011) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe76 (s : Cpu) : observationAt s 76 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off76 : offsets[76]! = 332 := rfl
@[simp] theorem target76 (s : Cpu) : destination 76 s = s.rip + 6 + 1011 := rfl
@[simp] theorem exec77 (s : Cpu) : effect 77 s = (
    (s.setReg .q .r10 s.regs.rdi).setRip (s.rip+3)) := rfl
@[simp] theorem observe77 (s : Cpu) : observationAt s 77 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off77 : offsets[77]! = 338 := rfl
@[simp] theorem exec78 (s : Cpu) : effect 78 s = (
    plus s .r10 s.regs.r10 40 4) := rfl
@[simp] theorem observe78 (s : Cpu) : observationAt s 78 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off78 : offsets[78]! = 341 := rfl
@[simp] theorem exec79 (s : Cpu) : effect 79 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe79 (s : Cpu) : observationAt s 79 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off79 : offsets[79]! = 345 := rfl
@[simp] theorem exec80 (s : Cpu) : effect 80 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 40 s.flags)).setReg .q .r9 (s.regs.r9-40)).setRip (s.rip+4)) := rfl
@[simp] theorem observe80 (s : Cpu) : observationAt s 80 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off80 : offsets[80]! = 348 := rfl
@[simp] theorem exec81 (s : Cpu) : effect 81 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 136 s.flags)).setRip (s.rip+7)) := rfl
@[simp] theorem observe81 (s : Cpu) : observationAt s 81 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off81 : offsets[81]! = 352 := rfl
@[simp] theorem exec82 (s : Cpu) : effect 82 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 984) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe82 (s : Cpu) : observationAt s 82 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off82 : offsets[82]! = 359 := rfl
@[simp] theorem target82 (s : Cpu) : destination 82 s = s.rip + 6 + 984 := rfl
@[simp] theorem exec83 (s : Cpu) : effect 83 s = (
    load s .r8 s.regs.r10 3) := rfl
@[simp] theorem observe83 (s : Cpu) : observationAt s 83 =
    ⟨s.rip,3,some (s.regs.r10,8),none⟩ := rfl
@[simp] theorem off83 : offsets[83]! = 365 := rfl
@[simp] theorem exec84 (s : Cpu) : effect 84 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe84 (s : Cpu) : observationAt s 84 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off84 : offsets[84]! = 368 := rfl
@[simp] theorem exec85 (s : Cpu) : effect 85 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 971) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe85 (s : Cpu) : observationAt s 85 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off85 : offsets[85]! = 372 := rfl
@[simp] theorem target85 (s : Cpu) : destination 85 s = s.rip + 6 + 971 := rfl
@[simp] theorem exec86 (s : Cpu) : effect 86 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 129 s.flags)).setRip (s.rip+7)) := rfl
@[simp] theorem observe86 (s : Cpu) : observationAt s 86 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off86 : offsets[86]! = 378 := rfl
@[simp] theorem exec87 (s : Cpu) : effect 87 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 958) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe87 (s : Cpu) : observationAt s 87 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off87 : offsets[87]! = 385 := rfl
@[simp] theorem target87 (s : Cpu) : destination 87 s = s.rip + 6 + 958 := rfl
@[simp] theorem exec88 (s : Cpu) : effect 88 s = (
    (s.setReg .q .rsi s.regs.r10).setRip (s.rip+3)) := rfl
@[simp] theorem observe88 (s : Cpu) : observationAt s 88 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off88 : offsets[88]! = 391 := rfl
@[simp] theorem exec89 (s : Cpu) : effect 89 s = (
    plus s .rsi s.regs.rsi 8 4) := rfl
@[simp] theorem observe89 (s : Cpu) : observationAt s 89 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off89 : offsets[89]! = 394 := rfl
@[simp] theorem exec90 (s : Cpu) : effect 90 s = (
    (s.setReg .d .rdx (Value.zext .b (s.mem.readSize .b s.regs.rsi))).setRip (s.rip+3)) := rfl
@[simp] theorem observe90 (s : Cpu) : observationAt s 90 =
    ⟨s.rip,3,some (s.regs.rsi,1),none⟩ := rfl
@[simp] theorem off90 : offsets[90]! = 398 := rfl
@[simp] theorem exec91 (s : Cpu) : effect 91 s = (
    (s.setFlags (Flags.sub .q s.regs.rdx 10 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe91 (s : Cpu) : observationAt s 91 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off91 : offsets[91]! = 401 := rfl
@[simp] theorem exec92 (s : Cpu) : effect 92 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 938) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe92 (s : Cpu) : observationAt s 92 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off92 : offsets[92]! = 405 := rfl
@[simp] theorem target92 (s : Cpu) : destination 92 s = s.rip + 6 + 938 := rfl
@[simp] theorem exec93 (s : Cpu) : effect 93 s = (
    plus s .rsi s.regs.rsi 1 4) := rfl
@[simp] theorem observe93 (s : Cpu) : observationAt s 93 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off93 : offsets[93]! = 411 := rfl
@[simp] theorem exec94 (s : Cpu) : effect 94 s = (
    ((s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8-1)).setRip (s.rip+4)) := rfl
@[simp] theorem observe94 (s : Cpu) : observationAt s 94 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off94 : offsets[94]! = 415 := rfl
@[simp] theorem exec95 (s : Cpu) : effect 95 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe95 (s : Cpu) : observationAt s 95 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off95 : offsets[95]! = 419 := rfl
@[simp] theorem exec96 (s : Cpu) : effect 96 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + (-27)) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe96 (s : Cpu) : observationAt s 96 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off96 : offsets[96]! = 423 := rfl
@[simp] theorem target96 (s : Cpu) : destination 96 s = s.rip + 2 + (-27) := rfl
@[simp] theorem exec97 (s : Cpu) : effect 97 s = (
    plus s .r10 s.regs.r10 136 7) := rfl
@[simp] theorem observe97 (s : Cpu) : observationAt s 97 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off97 : offsets[97]! = 425 := rfl
@[simp] theorem exec98 (s : Cpu) : effect 98 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 136 s.flags)).setReg .q .r9 (s.regs.r9-136)).setRip (s.rip+7)) := rfl
@[simp] theorem observe98 (s : Cpu) : observationAt s 98 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off98 : offsets[98]! = 432 := rfl
@[simp] theorem exec99 (s : Cpu) : effect 99 s = (
    ((s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+4)) := rfl
@[simp] theorem observe99 (s : Cpu) : observationAt s 99 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off99 : offsets[99]! = 439 := rfl
@[simp] theorem exec100 (s : Cpu) : effect 100 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe100 (s : Cpu) : observationAt s 100 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off100 : offsets[100]! = 443 := rfl
@[simp] theorem exec101 (s : Cpu) : effect 101 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + (-97)) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe101 (s : Cpu) : observationAt s 101 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off101 : offsets[101]! = 447 := rfl
@[simp] theorem target101 (s : Cpu) : destination 101 s = s.rip + 2 + (-97) := rfl
@[simp] theorem exec102 (s : Cpu) : effect 102 s = (
    s.setRip (s.rip + 5 + 902)) := rfl
@[simp] theorem observe102 (s : Cpu) : observationAt s 102 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off102 : offsets[102]! = 449 := rfl
@[simp] theorem target102 (s : Cpu) : destination 102 s = s.rip + 5 + 902 := rfl
@[simp] theorem exec103 (s : Cpu) : effect 103 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 10 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe103 (s : Cpu) : observationAt s 103 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off103 : offsets[103]! = 454 := rfl
@[simp] theorem exec104 (s : Cpu) : effect 104 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 35) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe104 (s : Cpu) : observationAt s 104 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off104 : offsets[104]! = 458 := rfl
@[simp] theorem target104 (s : Cpu) : destination 104 s = s.rip + 2 + 35 := rfl
@[simp] theorem exec105 (s : Cpu) : effect 105 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe105 (s : Cpu) : observationAt s 105 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off105 : offsets[105]! = 460 := rfl
@[simp] theorem exec106 (s : Cpu) : effect 106 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 879) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe106 (s : Cpu) : observationAt s 106 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off106 : offsets[106]! = 464 := rfl
@[simp] theorem target106 (s : Cpu) : destination 106 s = s.rip + 6 + 879 := rfl
@[simp] theorem exec107 (s : Cpu) : effect 107 s = (
    load s .rax (s.regs.rdi+24) 4) := rfl
@[simp] theorem observe107 (s : Cpu) : observationAt s 107 =
    ⟨s.rip,4,some (s.regs.rdi+24,8),none⟩ := rfl
@[simp] theorem off107 : offsets[107]! = 470 := rfl
@[simp] theorem exec108 (s : Cpu) : effect 108 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe108 (s : Cpu) : observationAt s 108 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off108 : offsets[108]! = 474 := rfl
@[simp] theorem exec109 (s : Cpu) : effect 109 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 32 s.flags)).setReg .q .r9 (s.regs.r9-32)).setRip (s.rip+4)) := rfl
@[simp] theorem observe109 (s : Cpu) : observationAt s 109 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off109 : offsets[109]! = 477 := rfl
@[simp] theorem exec110 (s : Cpu) : effect 110 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe110 (s : Cpu) : observationAt s 110 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off110 : offsets[110]! = 481 := rfl
@[simp] theorem exec111 (s : Cpu) : effect 111 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 859) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe111 (s : Cpu) : observationAt s 111 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off111 : offsets[111]! = 484 := rfl
@[simp] theorem target111 (s : Cpu) : destination 111 s = s.rip + 6 + 859 := rfl
@[simp] theorem exec112 (s : Cpu) : effect 112 s = (
    s.setRip (s.rip + 5 + 861)) := rfl
@[simp] theorem observe112 (s : Cpu) : observationAt s 112 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off112 : offsets[112]! = 490 := rfl
@[simp] theorem target112 (s : Cpu) : destination 112 s = s.rip + 5 + 861 := rfl
@[simp] theorem exec113 (s : Cpu) : effect 113 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 11 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe113 (s : Cpu) : observationAt s 113 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off113 : offsets[113]! = 495 := rfl
@[simp] theorem exec114 (s : Cpu) : effect 114 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 5) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe114 (s : Cpu) : observationAt s 114 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off114 : offsets[114]! = 499 := rfl
@[simp] theorem target114 (s : Cpu) : destination 114 s = s.rip + 2 + 5 := rfl
@[simp] theorem exec115 (s : Cpu) : effect 115 s = (
    s.setRip (s.rip + 5 + 850)) := rfl
@[simp] theorem observe115 (s : Cpu) : observationAt s 115 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off115 : offsets[115]! = 501 := rfl
@[simp] theorem target115 (s : Cpu) : destination 115 s = s.rip + 5 + 850 := rfl
@[simp] theorem exec116 (s : Cpu) : effect 116 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 12 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe116 (s : Cpu) : observationAt s 116 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off116 : offsets[116]! = 506 := rfl
@[simp] theorem exec117 (s : Cpu) : effect 117 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 5) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe117 (s : Cpu) : observationAt s 117 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off117 : offsets[117]! = 510 := rfl
@[simp] theorem target117 (s : Cpu) : destination 117 s = s.rip + 2 + 5 := rfl
@[simp] theorem exec118 (s : Cpu) : effect 118 s = (
    s.setRip (s.rip + 5 + 839)) := rfl
@[simp] theorem observe118 (s : Cpu) : observationAt s 118 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off118 : offsets[118]! = 512 := rfl
@[simp] theorem target118 (s : Cpu) : destination 118 s = s.rip + 5 + 839 := rfl
@[simp] theorem exec119 (s : Cpu) : effect 119 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 13 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe119 (s : Cpu) : observationAt s 119 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off119 : offsets[119]! = 517 := rfl
@[simp] theorem exec120 (s : Cpu) : effect 120 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 47) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe120 (s : Cpu) : observationAt s 120 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off120 : offsets[120]! = 521 := rfl
@[simp] theorem target120 (s : Cpu) : destination 120 s = s.rip + 2 + 47 := rfl
@[simp] theorem exec121 (s : Cpu) : effect 121 s = (
    load s .rax (s.regs.rdi+16) 4) := rfl
@[simp] theorem observe121 (s : Cpu) : observationAt s 121 =
    ⟨s.rip,4,some (s.regs.rdi+16,8),none⟩ := rfl
@[simp] theorem off121 : offsets[121]! = 523 := rfl
@[simp] theorem exec122 (s : Cpu) : effect 122 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe122 (s : Cpu) : observationAt s 122 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off122 : offsets[122]! = 527 := rfl
@[simp] theorem exec123 (s : Cpu) : effect 123 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 812) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe123 (s : Cpu) : observationAt s 123 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off123 : offsets[123]! = 531 := rfl
@[simp] theorem target123 (s : Cpu) : destination 123 s = s.rip + 6 + 812 := rfl
@[simp] theorem exec124 (s : Cpu) : effect 124 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)) := rfl
@[simp] theorem observe124 (s : Cpu) : observationAt s 124 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off124 : offsets[124]! = 537 := rfl
@[simp] theorem exec125 (s : Cpu) : effect 125 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 800) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe125 (s : Cpu) : observationAt s 125 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off125 : offsets[125]! = 543 := rfl
@[simp] theorem target125 (s : Cpu) : destination 125 s = s.rip + 6 + 800 := rfl
@[simp] theorem exec126 (s : Cpu) : effect 126 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe126 (s : Cpu) : observationAt s 126 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off126 : offsets[126]! = 549 := rfl
@[simp] theorem exec127 (s : Cpu) : effect 127 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 24 s.flags)).setReg .q .r9 (s.regs.r9-24)).setRip (s.rip+4)) := rfl
@[simp] theorem observe127 (s : Cpu) : observationAt s 127 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off127 : offsets[127]! = 552 := rfl
@[simp] theorem exec128 (s : Cpu) : effect 128 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe128 (s : Cpu) : observationAt s 128 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off128 : offsets[128]! = 556 := rfl
@[simp] theorem exec129 (s : Cpu) : effect 129 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 784) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe129 (s : Cpu) : observationAt s 129 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off129 : offsets[129]! = 559 := rfl
@[simp] theorem target129 (s : Cpu) : destination 129 s = s.rip + 6 + 784 := rfl
@[simp] theorem exec130 (s : Cpu) : effect 130 s = (
    s.setRip (s.rip + 5 + 786)) := rfl
@[simp] theorem observe130 (s : Cpu) : observationAt s 130 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off130 : offsets[130]! = 565 := rfl
@[simp] theorem target130 (s : Cpu) : destination 130 s = s.rip + 5 + 786 := rfl
@[simp] theorem exec131 (s : Cpu) : effect 131 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 14 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe131 (s : Cpu) : observationAt s 131 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off131 : offsets[131]! = 570 := rfl
@[simp] theorem exec132 (s : Cpu) : effect 132 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 47) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe132 (s : Cpu) : observationAt s 132 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off132 : offsets[132]! = 574 := rfl
@[simp] theorem target132 (s : Cpu) : destination 132 s = s.rip + 2 + 47 := rfl
@[simp] theorem exec133 (s : Cpu) : effect 133 s = (
    load s .rax (s.regs.rdi+16) 4) := rfl
@[simp] theorem observe133 (s : Cpu) : observationAt s 133 =
    ⟨s.rip,4,some (s.regs.rdi+16,8),none⟩ := rfl
@[simp] theorem off133 : offsets[133]! = 576 := rfl
@[simp] theorem exec134 (s : Cpu) : effect 134 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe134 (s : Cpu) : observationAt s 134 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off134 : offsets[134]! = 580 := rfl
@[simp] theorem exec135 (s : Cpu) : effect 135 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 759) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe135 (s : Cpu) : observationAt s 135 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off135 : offsets[135]! = 584 := rfl
@[simp] theorem target135 (s : Cpu) : destination 135 s = s.rip + 6 + 759 := rfl
@[simp] theorem exec136 (s : Cpu) : effect 136 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)) := rfl
@[simp] theorem observe136 (s : Cpu) : observationAt s 136 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off136 : offsets[136]! = 590 := rfl
@[simp] theorem exec137 (s : Cpu) : effect 137 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 747) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe137 (s : Cpu) : observationAt s 137 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off137 : offsets[137]! = 596 := rfl
@[simp] theorem target137 (s : Cpu) : destination 137 s = s.rip + 6 + 747 := rfl
@[simp] theorem exec138 (s : Cpu) : effect 138 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe138 (s : Cpu) : observationAt s 138 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off138 : offsets[138]! = 602 := rfl
@[simp] theorem exec139 (s : Cpu) : effect 139 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 24 s.flags)).setReg .q .r9 (s.regs.r9-24)).setRip (s.rip+4)) := rfl
@[simp] theorem observe139 (s : Cpu) : observationAt s 139 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off139 : offsets[139]! = 605 := rfl
@[simp] theorem exec140 (s : Cpu) : effect 140 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe140 (s : Cpu) : observationAt s 140 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off140 : offsets[140]! = 609 := rfl
@[simp] theorem exec141 (s : Cpu) : effect 141 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 731) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe141 (s : Cpu) : observationAt s 141 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off141 : offsets[141]! = 612 := rfl
@[simp] theorem target141 (s : Cpu) : destination 141 s = s.rip + 6 + 731 := rfl
@[simp] theorem exec142 (s : Cpu) : effect 142 s = (
    s.setRip (s.rip + 5 + 733)) := rfl
@[simp] theorem observe142 (s : Cpu) : observationAt s 142 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off142 : offsets[142]! = 618 := rfl
@[simp] theorem target142 (s : Cpu) : destination 142 s = s.rip + 5 + 733 := rfl
@[simp] theorem exec143 (s : Cpu) : effect 143 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 15 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe143 (s : Cpu) : observationAt s 143 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off143 : offsets[143]! = 623 := rfl
@[simp] theorem exec144 (s : Cpu) : effect 144 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 117) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe144 (s : Cpu) : observationAt s 144 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off144 : offsets[144]! = 627 := rfl
@[simp] theorem target144 (s : Cpu) : destination 144 s = s.rip + 2 + 117 := rfl
@[simp] theorem exec145 (s : Cpu) : effect 145 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 72 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe145 (s : Cpu) : observationAt s 145 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off145 : offsets[145]! = 629 := rfl
@[simp] theorem exec146 (s : Cpu) : effect 146 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 710) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe146 (s : Cpu) : observationAt s 146 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off146 : offsets[146]! = 633 := rfl
@[simp] theorem target146 (s : Cpu) : destination 146 s = s.rip + 6 + 710 := rfl
@[simp] theorem exec147 (s : Cpu) : effect 147 s = (
    load s .rax (s.regs.rdi+16) 4) := rfl
@[simp] theorem observe147 (s : Cpu) : observationAt s 147 =
    ⟨s.rip,4,some (s.regs.rdi+16,8),none⟩ := rfl
@[simp] theorem off147 : offsets[147]! = 639 := rfl
@[simp] theorem exec148 (s : Cpu) : effect 148 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe148 (s : Cpu) : observationAt s 148 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off148 : offsets[148]! = 643 := rfl
@[simp] theorem exec149 (s : Cpu) : effect 149 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 696) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe149 (s : Cpu) : observationAt s 149 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off149 : offsets[149]! = 647 := rfl
@[simp] theorem target149 (s : Cpu) : destination 149 s = s.rip + 6 + 696 := rfl
@[simp] theorem exec150 (s : Cpu) : effect 150 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 33 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe150 (s : Cpu) : observationAt s 150 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off150 : offsets[150]! = 653 := rfl
@[simp] theorem exec151 (s : Cpu) : effect 151 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 686) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe151 (s : Cpu) : observationAt s 151 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off151 : offsets[151]! = 657 := rfl
@[simp] theorem target151 (s : Cpu) : destination 151 s = s.rip + 6 + 686 := rfl
@[simp] theorem exec152 (s : Cpu) : effect 152 s = (
    load s .rax (s.regs.rdi+56) 4) := rfl
@[simp] theorem observe152 (s : Cpu) : observationAt s 152 =
    ⟨s.rip,4,some (s.regs.rdi+56,8),none⟩ := rfl
@[simp] theorem off152 : offsets[152]! = 663 := rfl
@[simp] theorem exec153 (s : Cpu) : effect 153 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe153 (s : Cpu) : observationAt s 153 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off153 : offsets[153]! = 667 := rfl
@[simp] theorem exec154 (s : Cpu) : effect 154 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 672) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe154 (s : Cpu) : observationAt s 154 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off154 : offsets[154]! = 671 := rfl
@[simp] theorem target154 (s : Cpu) : destination 154 s = s.rip + 6 + 672 := rfl
@[simp] theorem exec155 (s : Cpu) : effect 155 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)) := rfl
@[simp] theorem observe155 (s : Cpu) : observationAt s 155 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off155 : offsets[155]! = 677 := rfl
@[simp] theorem exec156 (s : Cpu) : effect 156 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 660) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe156 (s : Cpu) : observationAt s 156 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off156 : offsets[156]! = 683 := rfl
@[simp] theorem target156 (s : Cpu) : destination 156 s = s.rip + 6 + 660 := rfl
@[simp] theorem exec157 (s : Cpu) : effect 157 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe157 (s : Cpu) : observationAt s 157 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off157 : offsets[157]! = 689 := rfl
@[simp] theorem exec158 (s : Cpu) : effect 158 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 72 s.flags)).setReg .q .r9 (s.regs.r9-72)).setRip (s.rip+4)) := rfl
@[simp] theorem observe158 (s : Cpu) : observationAt s 158 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off158 : offsets[158]! = 692 := rfl
@[simp] theorem exec159 (s : Cpu) : effect 159 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe159 (s : Cpu) : observationAt s 159 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off159 : offsets[159]! = 696 := rfl
@[simp] theorem exec160 (s : Cpu) : effect 160 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 644) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe160 (s : Cpu) : observationAt s 160 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off160 : offsets[160]! = 699 := rfl
@[simp] theorem target160 (s : Cpu) : destination 160 s = s.rip + 6 + 644 := rfl
@[simp] theorem exec161 (s : Cpu) : effect 161 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setReg .q .r9 (s.regs.r9-s.regs.rax)).setRip (s.rip+3)) := rfl
@[simp] theorem observe161 (s : Cpu) : observationAt s 161 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off161 : offsets[161]! = 705 := rfl
@[simp] theorem exec162 (s : Cpu) : effect 162 s = (
    let v := s.regs.r9 &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)) := rfl
@[simp] theorem observe162 (s : Cpu) : observationAt s 162 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off162 : offsets[162]! = 708 := rfl
@[simp] theorem exec163 (s : Cpu) : effect 163 s = (
    load s .r10 (s.regs.rdx+696) 7) := rfl
@[simp] theorem observe163 (s : Cpu) : observationAt s 163 =
    ⟨s.rip,7,some (s.regs.rdx+696,8),none⟩ := rfl
@[simp] theorem off163 : offsets[163]! = 712 := rfl
@[simp] theorem exec164 (s : Cpu) : effect 164 s = (
    load s .rax (s.regs.rdi+64) 4) := rfl
@[simp] theorem observe164 (s : Cpu) : observationAt s 164 =
    ⟨s.rip,4,some (s.regs.rdi+64,8),none⟩ := rfl
@[simp] theorem off164 : offsets[164]! = 719 := rfl
@[simp] theorem exec165 (s : Cpu) : effect 165 s = (
    (s.setFlags (Flags.sub .q s.regs.r10 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe165 (s : Cpu) : observationAt s 165 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off165 : offsets[165]! = 723 := rfl
@[simp] theorem exec166 (s : Cpu) : effect 166 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 617) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe166 (s : Cpu) : observationAt s 166 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off166 : offsets[166]! = 726 := rfl
@[simp] theorem target166 (s : Cpu) : destination 166 s = s.rip + 6 + 617 := rfl
@[simp] theorem exec167 (s : Cpu) : effect 167 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe167 (s : Cpu) : observationAt s 167 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off167 : offsets[167]! = 732 := rfl
@[simp] theorem exec168 (s : Cpu) : effect 168 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 608) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe168 (s : Cpu) : observationAt s 168 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off168 : offsets[168]! = 735 := rfl
@[simp] theorem target168 (s : Cpu) : destination 168 s = s.rip + 6 + 608 := rfl
@[simp] theorem exec169 (s : Cpu) : effect 169 s = (
    s.setRip (s.rip + 5 + 610)) := rfl
@[simp] theorem observe169 (s : Cpu) : observationAt s 169 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off169 : offsets[169]! = 741 := rfl
@[simp] theorem target169 (s : Cpu) : destination 169 s = s.rip + 5 + 610 := rfl
@[simp] theorem exec170 (s : Cpu) : effect 170 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 16 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe170 (s : Cpu) : observationAt s 170 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off170 : offsets[170]! = 746 := rfl
@[simp] theorem exec171 (s : Cpu) : effect 171 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 39) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe171 (s : Cpu) : observationAt s 171 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off171 : offsets[171]! = 750 := rfl
@[simp] theorem target171 (s : Cpu) : destination 171 s = s.rip + 2 + 39 := rfl
@[simp] theorem exec172 (s : Cpu) : effect 172 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 64 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe172 (s : Cpu) : observationAt s 172 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off172 : offsets[172]! = 752 := rfl
@[simp] theorem exec173 (s : Cpu) : effect 173 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 587) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe173 (s : Cpu) : observationAt s 173 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off173 : offsets[173]! = 756 := rfl
@[simp] theorem target173 (s : Cpu) : destination 173 s = s.rip + 6 + 587 := rfl
@[simp] theorem exec174 (s : Cpu) : effect 174 s = (
    load s .rax (s.regs.rdi+24) 4) := rfl
@[simp] theorem observe174 (s : Cpu) : observationAt s 174 =
    ⟨s.rip,4,some (s.regs.rdi+24,8),none⟩ := rfl
@[simp] theorem off174 : offsets[174]! = 762 := rfl
@[simp] theorem exec175 (s : Cpu) : effect 175 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe175 (s : Cpu) : observationAt s 175 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off175 : offsets[175]! = 766 := rfl
@[simp] theorem exec176 (s : Cpu) : effect 176 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 573) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe176 (s : Cpu) : observationAt s 176 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off176 : offsets[176]! = 770 := rfl
@[simp] theorem target176 (s : Cpu) : destination 176 s = s.rip + 6 + 573 := rfl
@[simp] theorem exec177 (s : Cpu) : effect 177 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 33 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe177 (s : Cpu) : observationAt s 177 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off177 : offsets[177]! = 776 := rfl
@[simp] theorem exec178 (s : Cpu) : effect 178 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 563) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe178 (s : Cpu) : observationAt s 178 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off178 : offsets[178]! = 780 := rfl
@[simp] theorem target178 (s : Cpu) : destination 178 s = s.rip + 6 + 563 := rfl
@[simp] theorem exec179 (s : Cpu) : effect 179 s = (
    s.setRip (s.rip + 5 + 565)) := rfl
@[simp] theorem observe179 (s : Cpu) : observationAt s 179 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off179 : offsets[179]! = 786 := rfl
@[simp] theorem target179 (s : Cpu) : destination 179 s = s.rip + 5 + 565 := rfl
@[simp] theorem exec180 (s : Cpu) : effect 180 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 17 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe180 (s : Cpu) : observationAt s 180 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off180 : offsets[180]! = 791 := rfl
@[simp] theorem exec181 (s : Cpu) : effect 181 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 39) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe181 (s : Cpu) : observationAt s 181 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off181 : offsets[181]! = 795 := rfl
@[simp] theorem target181 (s : Cpu) : destination 181 s = s.rip + 2 + 39 := rfl
@[simp] theorem exec182 (s : Cpu) : effect 182 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe182 (s : Cpu) : observationAt s 182 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off182 : offsets[182]! = 797 := rfl
@[simp] theorem exec183 (s : Cpu) : effect 183 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 542) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe183 (s : Cpu) : observationAt s 183 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off183 : offsets[183]! = 801 := rfl
@[simp] theorem target183 (s : Cpu) : destination 183 s = s.rip + 6 + 542 := rfl
@[simp] theorem exec184 (s : Cpu) : effect 184 s = (
    load s .rax (s.regs.rdi+24) 4) := rfl
@[simp] theorem observe184 (s : Cpu) : observationAt s 184 =
    ⟨s.rip,4,some (s.regs.rdi+24,8),none⟩ := rfl
@[simp] theorem off184 : offsets[184]! = 807 := rfl
@[simp] theorem exec185 (s : Cpu) : effect 185 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe185 (s : Cpu) : observationAt s 185 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off185 : offsets[185]! = 811 := rfl
@[simp] theorem exec186 (s : Cpu) : effect 186 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 528) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe186 (s : Cpu) : observationAt s 186 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off186 : offsets[186]! = 815 := rfl
@[simp] theorem target186 (s : Cpu) : destination 186 s = s.rip + 6 + 528 := rfl
@[simp] theorem exec187 (s : Cpu) : effect 187 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 4 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe187 (s : Cpu) : observationAt s 187 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off187 : offsets[187]! = 821 := rfl
@[simp] theorem exec188 (s : Cpu) : effect 188 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 518) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe188 (s : Cpu) : observationAt s 188 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off188 : offsets[188]! = 825 := rfl
@[simp] theorem target188 (s : Cpu) : destination 188 s = s.rip + 6 + 518 := rfl
@[simp] theorem exec189 (s : Cpu) : effect 189 s = (
    s.setRip (s.rip + 5 + 520)) := rfl
@[simp] theorem observe189 (s : Cpu) : observationAt s 189 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off189 : offsets[189]! = 831 := rfl
@[simp] theorem target189 (s : Cpu) : destination 189 s = s.rip + 5 + 520 := rfl
@[simp] theorem exec190 (s : Cpu) : effect 190 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 18 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe190 (s : Cpu) : observationAt s 190 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off190 : offsets[190]! = 836 := rfl
@[simp] theorem exec191 (s : Cpu) : effect 191 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 15) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe191 (s : Cpu) : observationAt s 191 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off191 : offsets[191]! = 840 := rfl
@[simp] theorem target191 (s : Cpu) : destination 191 s = s.rip + 2 + 15 := rfl
@[simp] theorem exec192 (s : Cpu) : effect 192 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe192 (s : Cpu) : observationAt s 192 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off192 : offsets[192]! = 842 := rfl
@[simp] theorem exec193 (s : Cpu) : effect 193 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 497) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe193 (s : Cpu) : observationAt s 193 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off193 : offsets[193]! = 846 := rfl
@[simp] theorem target193 (s : Cpu) : destination 193 s = s.rip + 6 + 497 := rfl
@[simp] theorem exec194 (s : Cpu) : effect 194 s = (
    s.setRip (s.rip + 5 + 499)) := rfl
@[simp] theorem observe194 (s : Cpu) : observationAt s 194 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off194 : offsets[194]! = 852 := rfl
@[simp] theorem target194 (s : Cpu) : destination 194 s = s.rip + 5 + 499 := rfl
@[simp] theorem exec195 (s : Cpu) : effect 195 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 19 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe195 (s : Cpu) : observationAt s 195 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off195 : offsets[195]! = 857 := rfl
@[simp] theorem exec196 (s : Cpu) : effect 196 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 63) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe196 (s : Cpu) : observationAt s 196 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off196 : offsets[196]! = 861 := rfl
@[simp] theorem target196 (s : Cpu) : destination 196 s = s.rip + 2 + 63 := rfl
@[simp] theorem exec197 (s : Cpu) : effect 197 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 160 s.flags)).setRip (s.rip+7)) := rfl
@[simp] theorem observe197 (s : Cpu) : observationAt s 197 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off197 : offsets[197]! = 863 := rfl
@[simp] theorem exec198 (s : Cpu) : effect 198 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 473) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe198 (s : Cpu) : observationAt s 198 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off198 : offsets[198]! = 870 := rfl
@[simp] theorem target198 (s : Cpu) : destination 198 s = s.rip + 6 + 473 := rfl
@[simp] theorem exec199 (s : Cpu) : effect 199 s = (
    load s .rax (s.regs.rdi+16) 4) := rfl
@[simp] theorem observe199 (s : Cpu) : observationAt s 199 =
    ⟨s.rip,4,some (s.regs.rdi+16,8),none⟩ := rfl
@[simp] theorem off199 : offsets[199]! = 876 := rfl
@[simp] theorem exec200 (s : Cpu) : effect 200 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe200 (s : Cpu) : observationAt s 200 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off200 : offsets[200]! = 880 := rfl
@[simp] theorem exec201 (s : Cpu) : effect 201 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 459) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe201 (s : Cpu) : observationAt s 201 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off201 : offsets[201]! = 884 := rfl
@[simp] theorem target201 (s : Cpu) : destination 201 s = s.rip + 6 + 459 := rfl
@[simp] theorem exec202 (s : Cpu) : effect 202 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)) := rfl
@[simp] theorem observe202 (s : Cpu) : observationAt s 202 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off202 : offsets[202]! = 890 := rfl
@[simp] theorem exec203 (s : Cpu) : effect 203 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 447) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe203 (s : Cpu) : observationAt s 203 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off203 : offsets[203]! = 896 := rfl
@[simp] theorem target203 (s : Cpu) : destination 203 s = s.rip + 6 + 447 := rfl
@[simp] theorem exec204 (s : Cpu) : effect 204 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe204 (s : Cpu) : observationAt s 204 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off204 : offsets[204]! = 902 := rfl
@[simp] theorem exec205 (s : Cpu) : effect 205 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 160 s.flags)).setReg .q .r9 (s.regs.r9-160)).setRip (s.rip+7)) := rfl
@[simp] theorem observe205 (s : Cpu) : observationAt s 205 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off205 : offsets[205]! = 905 := rfl
@[simp] theorem exec206 (s : Cpu) : effect 206 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe206 (s : Cpu) : observationAt s 206 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off206 : offsets[206]! = 912 := rfl
@[simp] theorem exec207 (s : Cpu) : effect 207 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 428) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe207 (s : Cpu) : observationAt s 207 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off207 : offsets[207]! = 915 := rfl
@[simp] theorem target207 (s : Cpu) : destination 207 s = s.rip + 6 + 428 := rfl
@[simp] theorem exec208 (s : Cpu) : effect 208 s = (
    s.setRip (s.rip + 5 + 430)) := rfl
@[simp] theorem observe208 (s : Cpu) : observationAt s 208 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off208 : offsets[208]! = 921 := rfl
@[simp] theorem target208 (s : Cpu) : destination 208 s = s.rip + 5 + 430 := rfl
@[simp] theorem exec209 (s : Cpu) : effect 209 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 20 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe209 (s : Cpu) : observationAt s 209 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off209 : offsets[209]! = 926 := rfl
@[simp] theorem exec210 (s : Cpu) : effect 210 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 94) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe210 (s : Cpu) : observationAt s 210 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off210 : offsets[210]! = 930 := rfl
@[simp] theorem target210 (s : Cpu) : destination 210 s = s.rip + 2 + 94 := rfl
@[simp] theorem exec211 (s : Cpu) : effect 211 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe211 (s : Cpu) : observationAt s 211 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off211 : offsets[211]! = 932 := rfl
@[simp] theorem exec212 (s : Cpu) : effect 212 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 407) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe212 (s : Cpu) : observationAt s 212 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off212 : offsets[212]! = 936 := rfl
@[simp] theorem target212 (s : Cpu) : destination 212 s = s.rip + 6 + 407 := rfl
@[simp] theorem exec213 (s : Cpu) : effect 213 s = (
    load s .rax (s.regs.rdi+16) 4) := rfl
@[simp] theorem observe213 (s : Cpu) : observationAt s 213 =
    ⟨s.rip,4,some (s.regs.rdi+16,8),none⟩ := rfl
@[simp] theorem off213 : offsets[213]! = 942 := rfl
@[simp] theorem exec214 (s : Cpu) : effect 214 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 4 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe214 (s : Cpu) : observationAt s 214 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off214 : offsets[214]! = 946 := rfl
@[simp] theorem exec215 (s : Cpu) : effect 215 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 393) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe215 (s : Cpu) : observationAt s 215 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off215 : offsets[215]! = 950 := rfl
@[simp] theorem target215 (s : Cpu) : destination 215 s = s.rip + 6 + 393 := rfl
@[simp] theorem exec216 (s : Cpu) : effect 216 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe216 (s : Cpu) : observationAt s 216 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off216 : offsets[216]! = 956 := rfl
@[simp] theorem exec217 (s : Cpu) : effect 217 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 17) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe217 (s : Cpu) : observationAt s 217 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off217 : offsets[217]! = 960 := rfl
@[simp] theorem target217 (s : Cpu) : destination 217 s = s.rip + 2 + 17 := rfl
@[simp] theorem exec218 (s : Cpu) : effect 218 s = (
    load s .rax (s.regs.rdx+1216) 7) := rfl
@[simp] theorem observe218 (s : Cpu) : observationAt s 218 =
    ⟨s.rip,7,some (s.regs.rdx+1216,8),none⟩ := rfl
@[simp] theorem off218 : offsets[218]! = 962 := rfl
@[simp] theorem exec219 (s : Cpu) : effect 219 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe219 (s : Cpu) : observationAt s 219 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off219 : offsets[219]! = 969 := rfl
@[simp] theorem exec220 (s : Cpu) : effect 220 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 370) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe220 (s : Cpu) : observationAt s 220 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off220 : offsets[220]! = 973 := rfl
@[simp] theorem target220 (s : Cpu) : destination 220 s = s.rip + 6 + 370 := rfl
@[simp] theorem exec221 (s : Cpu) : effect 221 s = (
    load s .rax (s.regs.rdi+24) 4) := rfl
@[simp] theorem observe221 (s : Cpu) : observationAt s 221 =
    ⟨s.rip,4,some (s.regs.rdi+24,8),none⟩ := rfl
@[simp] theorem off221 : offsets[221]! = 979 := rfl
@[simp] theorem exec222 (s : Cpu) : effect 222 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe222 (s : Cpu) : observationAt s 222 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off222 : offsets[222]! = 983 := rfl
@[simp] theorem exec223 (s : Cpu) : effect 223 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 356) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe223 (s : Cpu) : observationAt s 223 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off223 : offsets[223]! = 987 := rfl
@[simp] theorem target223 (s : Cpu) : destination 223 s = s.rip + 6 + 356 := rfl
@[simp] theorem exec224 (s : Cpu) : effect 224 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)) := rfl
@[simp] theorem observe224 (s : Cpu) : observationAt s 224 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off224 : offsets[224]! = 993 := rfl
@[simp] theorem exec225 (s : Cpu) : effect 225 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 344) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe225 (s : Cpu) : observationAt s 225 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off225 : offsets[225]! = 999 := rfl
@[simp] theorem target225 (s : Cpu) : destination 225 s = s.rip + 6 + 344 := rfl
@[simp] theorem exec226 (s : Cpu) : effect 226 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe226 (s : Cpu) : observationAt s 226 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off226 : offsets[226]! = 1005 := rfl
@[simp] theorem exec227 (s : Cpu) : effect 227 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 32 s.flags)).setReg .q .r9 (s.regs.r9-32)).setRip (s.rip+4)) := rfl
@[simp] theorem observe227 (s : Cpu) : observationAt s 227 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off227 : offsets[227]! = 1008 := rfl
@[simp] theorem exec228 (s : Cpu) : effect 228 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe228 (s : Cpu) : observationAt s 228 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off228 : offsets[228]! = 1012 := rfl
@[simp] theorem exec229 (s : Cpu) : effect 229 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 328) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe229 (s : Cpu) : observationAt s 229 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off229 : offsets[229]! = 1015 := rfl
@[simp] theorem target229 (s : Cpu) : destination 229 s = s.rip + 6 + 328 := rfl
@[simp] theorem exec230 (s : Cpu) : effect 230 s = (
    s.setRip (s.rip + 5 + 330)) := rfl
@[simp] theorem observe230 (s : Cpu) : observationAt s 230 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off230 : offsets[230]! = 1021 := rfl
@[simp] theorem target230 (s : Cpu) : destination 230 s = s.rip + 5 + 330 := rfl
@[simp] theorem exec231 (s : Cpu) : effect 231 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 21 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe231 (s : Cpu) : observationAt s 231 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off231 : offsets[231]! = 1026 := rfl
@[simp] theorem exec232 (s : Cpu) : effect 232 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 47) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe232 (s : Cpu) : observationAt s 232 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off232 : offsets[232]! = 1030 := rfl
@[simp] theorem target232 (s : Cpu) : destination 232 s = s.rip + 2 + 47 := rfl
@[simp] theorem exec233 (s : Cpu) : effect 233 s = (
    load s .rax (s.regs.rdi+16) 4) := rfl
@[simp] theorem observe233 (s : Cpu) : observationAt s 233 =
    ⟨s.rip,4,some (s.regs.rdi+16,8),none⟩ := rfl
@[simp] theorem off233 : offsets[233]! = 1032 := rfl
@[simp] theorem exec234 (s : Cpu) : effect 234 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe234 (s : Cpu) : observationAt s 234 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off234 : offsets[234]! = 1036 := rfl
@[simp] theorem exec235 (s : Cpu) : effect 235 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 303) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe235 (s : Cpu) : observationAt s 235 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off235 : offsets[235]! = 1040 := rfl
@[simp] theorem target235 (s : Cpu) : destination 235 s = s.rip + 6 + 303 := rfl
@[simp] theorem exec236 (s : Cpu) : effect 236 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)) := rfl
@[simp] theorem observe236 (s : Cpu) : observationAt s 236 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off236 : offsets[236]! = 1046 := rfl
@[simp] theorem exec237 (s : Cpu) : effect 237 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 291) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe237 (s : Cpu) : observationAt s 237 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off237 : offsets[237]! = 1052 := rfl
@[simp] theorem target237 (s : Cpu) : destination 237 s = s.rip + 6 + 291 := rfl
@[simp] theorem exec238 (s : Cpu) : effect 238 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe238 (s : Cpu) : observationAt s 238 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off238 : offsets[238]! = 1058 := rfl
@[simp] theorem exec239 (s : Cpu) : effect 239 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 24 s.flags)).setReg .q .r9 (s.regs.r9-24)).setRip (s.rip+4)) := rfl
@[simp] theorem observe239 (s : Cpu) : observationAt s 239 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off239 : offsets[239]! = 1061 := rfl
@[simp] theorem exec240 (s : Cpu) : effect 240 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe240 (s : Cpu) : observationAt s 240 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off240 : offsets[240]! = 1065 := rfl
@[simp] theorem exec241 (s : Cpu) : effect 241 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 275) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe241 (s : Cpu) : observationAt s 241 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off241 : offsets[241]! = 1068 := rfl
@[simp] theorem target241 (s : Cpu) : destination 241 s = s.rip + 6 + 275 := rfl
@[simp] theorem exec242 (s : Cpu) : effect 242 s = (
    s.setRip (s.rip + 5 + 277)) := rfl
@[simp] theorem observe242 (s : Cpu) : observationAt s 242 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off242 : offsets[242]! = 1074 := rfl
@[simp] theorem target242 (s : Cpu) : destination 242 s = s.rip + 5 + 277 := rfl
@[simp] theorem exec243 (s : Cpu) : effect 243 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 22 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe243 (s : Cpu) : observationAt s 243 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off243 : offsets[243]! = 1079 := rfl
@[simp] theorem exec244 (s : Cpu) : effect 244 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 140) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe244 (s : Cpu) : observationAt s 244 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off244 : offsets[244]! = 1083 := rfl
@[simp] theorem target244 (s : Cpu) : destination 244 s = s.rip + 6 + 140 := rfl
@[simp] theorem exec245 (s : Cpu) : effect 245 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 56 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe245 (s : Cpu) : observationAt s 245 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off245 : offsets[245]! = 1089 := rfl
@[simp] theorem exec246 (s : Cpu) : effect 246 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 250) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe246 (s : Cpu) : observationAt s 246 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off246 : offsets[246]! = 1093 := rfl
@[simp] theorem target246 (s : Cpu) : destination 246 s = s.rip + 6 + 250 := rfl
@[simp] theorem exec247 (s : Cpu) : effect 247 s = (
    load s .rax (s.regs.rdi+24) 4) := rfl
@[simp] theorem observe247 (s : Cpu) : observationAt s 247 =
    ⟨s.rip,4,some (s.regs.rdi+24,8),none⟩ := rfl
@[simp] theorem off247 : offsets[247]! = 1099 := rfl
@[simp] theorem exec248 (s : Cpu) : effect 248 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe248 (s : Cpu) : observationAt s 248 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off248 : offsets[248]! = 1103 := rfl
@[simp] theorem exec249 (s : Cpu) : effect 249 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 236) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe249 (s : Cpu) : observationAt s 249 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off249 : offsets[249]! = 1107 := rfl
@[simp] theorem target249 (s : Cpu) : destination 249 s = s.rip + 6 + 236 := rfl
@[simp] theorem exec250 (s : Cpu) : effect 250 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)) := rfl
@[simp] theorem observe250 (s : Cpu) : observationAt s 250 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off250 : offsets[250]! = 1113 := rfl
@[simp] theorem exec251 (s : Cpu) : effect 251 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 224) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe251 (s : Cpu) : observationAt s 251 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off251 : offsets[251]! = 1119 := rfl
@[simp] theorem target251 (s : Cpu) : destination 251 s = s.rip + 6 + 224 := rfl
@[simp] theorem exec252 (s : Cpu) : effect 252 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe252 (s : Cpu) : observationAt s 252 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off252 : offsets[252]! = 1125 := rfl
@[simp] theorem exec253 (s : Cpu) : effect 253 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 56 s.flags)).setReg .q .r9 (s.regs.r9-56)).setRip (s.rip+4)) := rfl
@[simp] theorem observe253 (s : Cpu) : observationAt s 253 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off253 : offsets[253]! = 1128 := rfl
@[simp] theorem exec254 (s : Cpu) : effect 254 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe254 (s : Cpu) : observationAt s 254 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off254 : offsets[254]! = 1132 := rfl
@[simp] theorem exec255 (s : Cpu) : effect 255 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 208) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe255 (s : Cpu) : observationAt s 255 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off255 : offsets[255]! = 1135 := rfl
@[simp] theorem target255 (s : Cpu) : destination 255 s = s.rip + 6 + 208 := rfl
@[simp] theorem exec256 (s : Cpu) : effect 256 s = (
    load s .r10 (s.regs.rdx+688) 7) := rfl
@[simp] theorem observe256 (s : Cpu) : observationAt s 256 =
    ⟨s.rip,7,some (s.regs.rdx+688,8),none⟩ := rfl
@[simp] theorem off256 : offsets[256]! = 1141 := rfl
@[simp] theorem exec257 (s : Cpu) : effect 257 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setReg .q .r9 (s.regs.r9-s.regs.rax)).setRip (s.rip+3)) := rfl
@[simp] theorem observe257 (s : Cpu) : observationAt s 257 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off257 : offsets[257]! = 1148 := rfl
@[simp] theorem exec258 (s : Cpu) : effect 258 s = (
    let v := s.regs.r9 &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)) := rfl
@[simp] theorem observe258 (s : Cpu) : observationAt s 258 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off258 : offsets[258]! = 1151 := rfl
@[simp] theorem exec259 (s : Cpu) : effect 259 s = (
    load s .rax (s.regs.rdi+32) 4) := rfl
@[simp] theorem observe259 (s : Cpu) : observationAt s 259 =
    ⟨s.rip,4,some (s.regs.rdi+32,8),none⟩ := rfl
@[simp] theorem off259 : offsets[259]! = 1155 := rfl
@[simp] theorem exec260 (s : Cpu) : effect 260 s = (
    (s.setFlags (Flags.sub .q s.regs.r10 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe260 (s : Cpu) : observationAt s 260 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off260 : offsets[260]! = 1159 := rfl
@[simp] theorem exec261 (s : Cpu) : effect 261 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 181) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe261 (s : Cpu) : observationAt s 261 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off261 : offsets[261]! = 1162 := rfl
@[simp] theorem target261 (s : Cpu) : destination 261 s = s.rip + 6 + 181 := rfl
@[simp] theorem exec262 (s : Cpu) : effect 262 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe262 (s : Cpu) : observationAt s 262 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off262 : offsets[262]! = 1168 := rfl
@[simp] theorem exec263 (s : Cpu) : effect 263 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 172) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe263 (s : Cpu) : observationAt s 263 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off263 : offsets[263]! = 1171 := rfl
@[simp] theorem target263 (s : Cpu) : destination 263 s = s.rip + 6 + 172 := rfl
@[simp] theorem exec264 (s : Cpu) : effect 264 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setReg .q .r9 (s.regs.r9-s.regs.rax)).setRip (s.rip+3)) := rfl
@[simp] theorem observe264 (s : Cpu) : observationAt s 264 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off264 : offsets[264]! = 1177 := rfl
@[simp] theorem exec265 (s : Cpu) : effect 265 s = (
    let v := s.regs.r9 &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)) := rfl
@[simp] theorem observe265 (s : Cpu) : observationAt s 265 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off265 : offsets[265]! = 1180 := rfl
@[simp] theorem exec266 (s : Cpu) : effect 266 s = (
    load s .rax (s.regs.rdi+40) 4) := rfl
@[simp] theorem observe266 (s : Cpu) : observationAt s 266 =
    ⟨s.rip,4,some (s.regs.rdi+40,8),none⟩ := rfl
@[simp] theorem off266 : offsets[266]! = 1184 := rfl
@[simp] theorem exec267 (s : Cpu) : effect 267 s = (
    (s.setFlags (Flags.sub .q s.regs.r10 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe267 (s : Cpu) : observationAt s 267 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off267 : offsets[267]! = 1188 := rfl
@[simp] theorem exec268 (s : Cpu) : effect 268 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 152) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe268 (s : Cpu) : observationAt s 268 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off268 : offsets[268]! = 1191 := rfl
@[simp] theorem target268 (s : Cpu) : destination 268 s = s.rip + 6 + 152 := rfl
@[simp] theorem exec269 (s : Cpu) : effect 269 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe269 (s : Cpu) : observationAt s 269 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off269 : offsets[269]! = 1197 := rfl
@[simp] theorem exec270 (s : Cpu) : effect 270 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 143) else s.setRip (s.rip+6)) := rfl
@[simp] theorem observe270 (s : Cpu) : observationAt s 270 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off270 : offsets[270]! = 1200 := rfl
@[simp] theorem target270 (s : Cpu) : destination 270 s = s.rip + 6 + 143 := rfl
@[simp] theorem exec271 (s : Cpu) : effect 271 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setReg .q .r9 (s.regs.r9-s.regs.rax)).setRip (s.rip+3)) := rfl
@[simp] theorem observe271 (s : Cpu) : observationAt s 271 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off271 : offsets[271]! = 1206 := rfl
@[simp] theorem exec272 (s : Cpu) : effect 272 s = (
    let v := s.regs.r9 &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)) := rfl
@[simp] theorem observe272 (s : Cpu) : observationAt s 272 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off272 : offsets[272]! = 1209 := rfl
@[simp] theorem exec273 (s : Cpu) : effect 273 s = (
    load s .rax (s.regs.rdi+48) 4) := rfl
@[simp] theorem observe273 (s : Cpu) : observationAt s 273 =
    ⟨s.rip,4,some (s.regs.rdi+48,8),none⟩ := rfl
@[simp] theorem off273 : offsets[273]! = 1213 := rfl
@[simp] theorem exec274 (s : Cpu) : effect 274 s = (
    (s.setFlags (Flags.sub .q s.regs.r10 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe274 (s : Cpu) : observationAt s 274 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off274 : offsets[274]! = 1217 := rfl
@[simp] theorem exec275 (s : Cpu) : effect 275 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 127) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe275 (s : Cpu) : observationAt s 275 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off275 : offsets[275]! = 1220 := rfl
@[simp] theorem target275 (s : Cpu) : destination 275 s = s.rip + 2 + 127 := rfl
@[simp] theorem exec276 (s : Cpu) : effect 276 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe276 (s : Cpu) : observationAt s 276 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off276 : offsets[276]! = 1222 := rfl
@[simp] theorem exec277 (s : Cpu) : effect 277 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 122) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe277 (s : Cpu) : observationAt s 277 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off277 : offsets[277]! = 1225 := rfl
@[simp] theorem target277 (s : Cpu) : destination 277 s = s.rip + 2 + 122 := rfl
@[simp] theorem exec278 (s : Cpu) : effect 278 s = (
    s.setRip (s.rip + 2 + 127)) := rfl
@[simp] theorem observe278 (s : Cpu) : observationAt s 278 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off278 : offsets[278]! = 1227 := rfl
@[simp] theorem target278 (s : Cpu) : destination 278 s = s.rip + 2 + 127 := rfl
@[simp] theorem exec279 (s : Cpu) : effect 279 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 23 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe279 (s : Cpu) : observationAt s 279 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off279 : offsets[279]! = 1229 := rfl
@[simp] theorem exec280 (s : Cpu) : effect 280 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 54) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe280 (s : Cpu) : observationAt s 280 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off280 : offsets[280]! = 1233 := rfl
@[simp] theorem target280 (s : Cpu) : destination 280 s = s.rip + 2 + 54 := rfl
@[simp] theorem exec281 (s : Cpu) : effect 281 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 40 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe281 (s : Cpu) : observationAt s 281 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off281 : offsets[281]! = 1235 := rfl
@[simp] theorem exec282 (s : Cpu) : effect 282 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 108) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe282 (s : Cpu) : observationAt s 282 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off282 : offsets[282]! = 1239 := rfl
@[simp] theorem target282 (s : Cpu) : destination 282 s = s.rip + 2 + 108 := rfl
@[simp] theorem exec283 (s : Cpu) : effect 283 s = (
    load s .rax (s.regs.rdi+24) 4) := rfl
@[simp] theorem observe283 (s : Cpu) : observationAt s 283 =
    ⟨s.rip,4,some (s.regs.rdi+24,8),none⟩ := rfl
@[simp] theorem off283 : offsets[283]! = 1241 := rfl
@[simp] theorem exec284 (s : Cpu) : effect 284 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe284 (s : Cpu) : observationAt s 284 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off284 : offsets[284]! = 1245 := rfl
@[simp] theorem exec285 (s : Cpu) : effect 285 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 98) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe285 (s : Cpu) : observationAt s 285 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off285 : offsets[285]! = 1249 := rfl
@[simp] theorem target285 (s : Cpu) : destination 285 s = s.rip + 2 + 98 := rfl
@[simp] theorem exec286 (s : Cpu) : effect 286 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 3 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe286 (s : Cpu) : observationAt s 286 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off286 : offsets[286]! = 1251 := rfl
@[simp] theorem exec287 (s : Cpu) : effect 287 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 92) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe287 (s : Cpu) : observationAt s 287 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off287 : offsets[287]! = 1255 := rfl
@[simp] theorem target287 (s : Cpu) : destination 287 s = s.rip + 2 + 92 := rfl
@[simp] theorem exec288 (s : Cpu) : effect 288 s = (
    load s .rax (s.regs.rdi+32) 4) := rfl
@[simp] theorem observe288 (s : Cpu) : observationAt s 288 =
    ⟨s.rip,4,some (s.regs.rdi+32,8),none⟩ := rfl
@[simp] theorem off288 : offsets[288]! = 1257 := rfl
@[simp] theorem exec289 (s : Cpu) : effect 289 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe289 (s : Cpu) : observationAt s 289 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off289 : offsets[289]! = 1261 := rfl
@[simp] theorem exec290 (s : Cpu) : effect 290 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 82) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe290 (s : Cpu) : observationAt s 290 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off290 : offsets[290]! = 1265 := rfl
@[simp] theorem target290 (s : Cpu) : destination 290 s = s.rip + 2 + 82 := rfl
@[simp] theorem exec291 (s : Cpu) : effect 291 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)) := rfl
@[simp] theorem observe291 (s : Cpu) : observationAt s 291 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off291 : offsets[291]! = 1267 := rfl
@[simp] theorem exec292 (s : Cpu) : effect 292 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 74) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe292 (s : Cpu) : observationAt s 292 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off292 : offsets[292]! = 1273 := rfl
@[simp] theorem target292 (s : Cpu) : destination 292 s = s.rip + 2 + 74 := rfl
@[simp] theorem exec293 (s : Cpu) : effect 293 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe293 (s : Cpu) : observationAt s 293 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off293 : offsets[293]! = 1275 := rfl
@[simp] theorem exec294 (s : Cpu) : effect 294 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 40 s.flags)).setReg .q .r9 (s.regs.r9-40)).setRip (s.rip+4)) := rfl
@[simp] theorem observe294 (s : Cpu) : observationAt s 294 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off294 : offsets[294]! = 1278 := rfl
@[simp] theorem exec295 (s : Cpu) : effect 295 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe295 (s : Cpu) : observationAt s 295 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off295 : offsets[295]! = 1282 := rfl
@[simp] theorem exec296 (s : Cpu) : effect 296 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 62) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe296 (s : Cpu) : observationAt s 296 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off296 : offsets[296]! = 1285 := rfl
@[simp] theorem target296 (s : Cpu) : destination 296 s = s.rip + 2 + 62 := rfl
@[simp] theorem exec297 (s : Cpu) : effect 297 s = (
    s.setRip (s.rip + 2 + 67)) := rfl
@[simp] theorem observe297 (s : Cpu) : observationAt s 297 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off297 : offsets[297]! = 1287 := rfl
@[simp] theorem target297 (s : Cpu) : destination 297 s = s.rip + 2 + 67 := rfl
@[simp] theorem exec298 (s : Cpu) : effect 298 s = (
    (s.setFlags (Flags.sub .q s.regs.r8 24 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe298 (s : Cpu) : observationAt s 298 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off298 : offsets[298]! = 1289 := rfl
@[simp] theorem exec299 (s : Cpu) : effect 299 s = (
    if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 54) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe299 (s : Cpu) : observationAt s 299 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off299 : offsets[299]! = 1293 := rfl
@[simp] theorem target299 (s : Cpu) : destination 299 s = s.rip + 2 + 54 := rfl
@[simp] theorem exec300 (s : Cpu) : effect 300 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 64 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe300 (s : Cpu) : observationAt s 300 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off300 : offsets[300]! = 1295 := rfl
@[simp] theorem exec301 (s : Cpu) : effect 301 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 48) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe301 (s : Cpu) : observationAt s 301 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off301 : offsets[301]! = 1299 := rfl
@[simp] theorem target301 (s : Cpu) : destination 301 s = s.rip + 2 + 48 := rfl
@[simp] theorem exec302 (s : Cpu) : effect 302 s = (
    load s .rax (s.regs.rdx+1520) 7) := rfl
@[simp] theorem observe302 (s : Cpu) : observationAt s 302 =
    ⟨s.rip,7,some (s.regs.rdx+1520,8),none⟩ := rfl
@[simp] theorem off302 : offsets[302]! = 1301 := rfl
@[simp] theorem exec303 (s : Cpu) : effect 303 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)) := rfl
@[simp] theorem observe303 (s : Cpu) : observationAt s 303 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off303 : offsets[303]! = 1308 := rfl
@[simp] theorem exec304 (s : Cpu) : effect 304 s = (
    if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 35) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe304 (s : Cpu) : observationAt s 304 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off304 : offsets[304]! = 1312 := rfl
@[simp] theorem target304 (s : Cpu) : destination 304 s = s.rip + 2 + 35 := rfl
@[simp] theorem exec305 (s : Cpu) : effect 305 s = (
    (s.setFlags (Flags.sub .q s.regs.rcx 65601 s.flags)).setRip (s.rip+7)) := rfl
@[simp] theorem observe305 (s : Cpu) : observationAt s 305 =
    ⟨s.rip,7,none,none⟩ := rfl
@[simp] theorem off305 : offsets[305]! = 1314 := rfl
@[simp] theorem exec306 (s : Cpu) : effect 306 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 26) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe306 (s : Cpu) : observationAt s 306 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off306 : offsets[306]! = 1321 := rfl
@[simp] theorem target306 (s : Cpu) : destination 306 s = s.rip + 2 + 26 := rfl
@[simp] theorem exec307 (s : Cpu) : effect 307 s = (
    load s .rax (s.regs.rdi+56) 4) := rfl
@[simp] theorem observe307 (s : Cpu) : observationAt s 307 =
    ⟨s.rip,4,some (s.regs.rdi+56,8),none⟩ := rfl
@[simp] theorem off307 : offsets[307]! = 1323 := rfl
@[simp] theorem exec308 (s : Cpu) : effect 308 s = (
    (s.setFlags (Flags.sub .q s.regs.rax 65536 s.flags)).setRip (s.rip+6)) := rfl
@[simp] theorem observe308 (s : Cpu) : observationAt s 308 =
    ⟨s.rip,6,none,none⟩ := rfl
@[simp] theorem off308 : offsets[308]! = 1327 := rfl
@[simp] theorem exec309 (s : Cpu) : effect 309 s = (
    if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 14) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe309 (s : Cpu) : observationAt s 309 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off309 : offsets[309]! = 1333 := rfl
@[simp] theorem target309 (s : Cpu) : destination 309 s = s.rip + 2 + 14 := rfl
@[simp] theorem exec310 (s : Cpu) : effect 310 s = (
    (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)) := rfl
@[simp] theorem observe310 (s : Cpu) : observationAt s 310 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off310 : offsets[310]! = 1335 := rfl
@[simp] theorem exec311 (s : Cpu) : effect 311 s = (
    ((s.setFlags (Flags.sub .q s.regs.r9 64 s.flags)).setReg .q .r9 (s.regs.r9-64)).setRip (s.rip+4)) := rfl
@[simp] theorem observe311 (s : Cpu) : observationAt s 311 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off311 : offsets[311]! = 1338 := rfl
@[simp] theorem exec312 (s : Cpu) : effect 312 s = (
    (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)) := rfl
@[simp] theorem observe312 (s : Cpu) : observationAt s 312 =
    ⟨s.rip,3,none,none⟩ := rfl
@[simp] theorem off312 : offsets[312]! = 1342 := rfl
@[simp] theorem exec313 (s : Cpu) : effect 313 s = (
    if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 2) else s.setRip (s.rip+2)) := rfl
@[simp] theorem observe313 (s : Cpu) : observationAt s 313 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off313 : offsets[313]! = 1345 := rfl
@[simp] theorem target313 (s : Cpu) : destination 313 s = s.rip + 2 + 2 := rfl
@[simp] theorem exec314 (s : Cpu) : effect 314 s = (
    s.setRip (s.rip + 2 + 14)) := rfl
@[simp] theorem observe314 (s : Cpu) : observationAt s 314 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off314 : offsets[314]! = 1347 := rfl
@[simp] theorem target314 (s : Cpu) : destination 314 s = s.rip + 2 + 14 := rfl
@[simp] theorem exec315 (s : Cpu) : effect 315 s = (
    (s.setReg .d .rax 2).setRip (s.rip+5)) := rfl
@[simp] theorem observe315 (s : Cpu) : observationAt s 315 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off315 : offsets[315]! = 1349 := rfl
@[simp] theorem exec316 (s : Cpu) : effect 316 s = (
    s.setRip (s.rip + 2 + 16)) := rfl
@[simp] theorem observe316 (s : Cpu) : observationAt s 316 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off316 : offsets[316]! = 1354 := rfl
@[simp] theorem target316 (s : Cpu) : destination 316 s = s.rip + 2 + 16 := rfl
@[simp] theorem exec317 (s : Cpu) : effect 317 s = (
    (s.setReg .d .rax 0).setRip (s.rip+5)) := rfl
@[simp] theorem observe317 (s : Cpu) : observationAt s 317 =
    ⟨s.rip,5,none,none⟩ := rfl
@[simp] theorem off317 : offsets[317]! = 1356 := rfl
@[simp] theorem exec318 (s : Cpu) : effect 318 s = (
    s.setRip (s.rip + 2 + 9)) := rfl
@[simp] theorem observe318 (s : Cpu) : observationAt s 318 =
    ⟨s.rip,2,none,none⟩ := rfl
@[simp] theorem off318 : offsets[318]! = 1361 := rfl
@[simp] theorem target318 (s : Cpu) : destination 318 s = s.rip + 2 + 9 := rfl
@[simp] theorem exec319 (s : Cpu) : effect 319 s = (
    plus s .rdi s.regs.rdi 24 4) := rfl
@[simp] theorem observe319 (s : Cpu) : observationAt s 319 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off319 : offsets[319]! = 1363 := rfl
@[simp] theorem exec320 (s : Cpu) : effect 320 s = (
    callEffect 20 s) := rfl
@[simp] theorem observe320 (s : Cpu) : observationAt s 320 =
    ⟨s.rip,5,none,some (s.regs.rsp-8,8)⟩ := rfl
@[simp] theorem off320 : offsets[320]! = 1367 := rfl
@[simp] theorem target320 (s : Cpu) : destination 320 s = s.rip + 5 + 20 := rfl
@[simp] theorem exec321 (s : Cpu) : effect 321 s = (
    plus s .rsp s.regs.rsp 8 4) := rfl
@[simp] theorem observe321 (s : Cpu) : observationAt s 321 =
    ⟨s.rip,4,none,none⟩ := rfl
@[simp] theorem off321 : offsets[321]! = 1372 := rfl
@[simp] theorem exec322 (s : Cpu) : effect 322 s = (
    (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)) := rfl
@[simp] theorem observe322 (s : Cpu) : observationAt s 322 =
    ⟨s.rip,1,some (s.regs.rsp,8),none⟩ := rfl
@[simp] theorem off322 : offsets[322]! = 1376 := rfl

end Libp2p.CheckEvent.X86_64
