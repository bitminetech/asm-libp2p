import Proofs.FanoutClearTopicX86_64Unique

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def quietRegisters (s : Cpu) : List Val :=
  [s.regs.r8,s.regs.r9,s.regs.r10,s.regs.r11,s.regs.r14,s.regs.r15]

private def quietEffect (s : Cpu) (inst : Instr) : Prop :=
  ambient (step inst s) = ambient s ∧ quietRegisters (step inst s) = quietRegisters s

macro "discharge_wrapper_frame" running:ident : tactic => `(tactic|
  (simp [quietEffect, step, ambient, quietRegisters, Cpu.stopped, Op.lockIllegal, (show _ from $running),
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.setRipChecked, Cpu.halt,
    Cpu.undefBit, Cpu.push, Cpu.popValue, Ea.addr, Ea.offset, Regs.get, Regs.set, memory, imulrEncodable]))

private theorem wrapperQuiet (s : Cpu) (live : s.ms = none) (i : Fin 37) :
    let t := step instructions[i.val]! s
    ambient t = ambient s ∧ quietRegisters t = quietRegisters s := by
  obtain ⟨i, bound⟩ := i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
    i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
    i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨
    i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change quietEffect s ⟨.push .q (.reg .rbx), 1⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.push .q (.reg .rbp), 1⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.push .q (.reg .r12), 2⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.push .q (.reg .r13), 2⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (.reg .r13) (memory .rsi), 3⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (.reg .rbp) (memory .rsi 8), 4⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .cmp .q (.reg .r12) (memory .rbx 1336), 7⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.jcc .ae 75, 2⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (memory .rsp) (.reg .r12), 4⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (memory .rsp 8) (.reg .r13), 5⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.call (.rel (-19132)), 5⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (.reg .rax) (memory .rsp 16), 5⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (.reg .rcx) (memory .rax), 3⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .test .q (.reg .rcx) (.imm 4), 7⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.jcc .e 25, 2⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .and .q (.reg .rcx) (.imm (-5)), 4⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (memory .rax) (.reg .rcx), 3⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (.reg .rcx) (memory .rbp 296), 7⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (memory .rbp 296) (.reg .rcx), 7⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.un .inc .q (.reg .r12), 3⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.jmp (.rel (-84)), 2⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.pop .q (.reg .r13), 2⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.pop .q (.reg .r12), 2⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.pop .q (.reg .rbp), 1⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.pop .q (.reg .rbx), 1⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.ret, 1⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split

private theorem leafQuiet (s : Cpu) (live : s.ms = none) (i : Fin PeerTopicAt.X86_64.instructions.length) :
    let t := step PeerTopicAt.X86_64.instructions[i.val] s
    ambient t = ambient s ∧ quietRegisters t = quietRegisters s := by
  obtain ⟨i, fit⟩ := i
  change i < 8 at fit
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change quietEffect s ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1352}), 7⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.imulr .q .rax (.mem {base := some .rsi}) none, 4⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.shift .shl .q (.reg .rax) (.imm8 6), 4⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1360}), 7⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split
  · change quietEffect s ⟨.ret, 1⟩
    discharge_wrapper_frame live
    all_goals repeat first | (solve | simp only [eq_self, and_self]) | split

theorem Step.quiet {base : Val} {s t : Cpu} {event : Event} (edge : Step base s t event) :
    ambient t = ambient s ∧ quietRegisters t = quietRegisters s := by
  cases edge with
  | wrapper i running _ _ => exact wrapperQuiet _ running i
  | peerTopic _ leafStep =>
    cases leafStep with
    | exec i running _ => exact leafQuiet _ running i

theorem Retires.quiet {base : Val} {s t : Cpu} {events : List Event} :
    Retires base events s t → ambient t = ambient s ∧ quietRegisters t = quietRegisters s := by
  intro run
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | next edge _ ih =>
    exact ⟨ih.1.trans edge.quiet.1, ih.2.trans edge.quiet.2⟩

end Libp2p.FanoutClearTopic.X86_64
