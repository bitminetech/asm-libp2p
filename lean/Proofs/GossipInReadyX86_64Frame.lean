import Proofs.GossipInReadyX86_64Finish

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def quietRegisters (s : Cpu) : List Val :=
  [s.regs.rbx,s.regs.rbp,s.regs.r12,s.regs.r13,s.regs.r8,s.regs.r9,s.regs.r10,s.regs.r11,s.regs.r14,s.regs.r15]

private def quietEffect (s : Cpu) (inst : Instr) : Prop :=
  ambient (step inst s) = ambient s ∧ quietRegisters (step inst s) = quietRegisters s ∧ (step inst s).oracle.bits = s.oracle.bits

macro "check_inbound_frame" running:ident : tactic => `(tactic|
  (simp [quietEffect, step, ambient, quietRegisters, Cpu.stopped, Op.lockIllegal, (show _ from $running),
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.setRipChecked, Cpu.halt,
    Cpu.undefBit, Cpu.push, Cpu.popValue, Ea.addr, Ea.offset, Regs.get, Regs.set, stack, imulrEncodable]))

private theorem wrapperQuiet (s : Cpu) (live : s.ms = none) (i : Fin 21) :
    let t := step instructions[i.val]! s
    ambient t = ambient s ∧ quietRegisters t = quietRegisters s ∧ t.oracle.bits = s.oracle.bits := by
  obtain ⟨i, fit⟩ := i
  change i < 21 at fit
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change quietEffect s ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (stack 0) (.reg .rdi), 4⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (stack 8) (.reg .rsi), 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.call (.rel (-24231)), 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (.reg .rdi) (stack 0), 4⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (.reg .rax) (stack 8), 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (.reg .rax) (.mem {base := some .rax}), 3⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rax, disp := 56}), 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (stack 24) (.reg .rax), 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.call (.rel (-9836)), 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (.reg .rax) (stack 32), 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.bin .add .q (.reg .rax) (stack 0), 4⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (.reg .rcx) (stack 16), 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (.mem {base := some .rax, disp := 88}) (.reg .rcx), 4⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.bin .and .q (.mem {base := some .rax, disp := 72}) (.imm (-113)), 5⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.ret, 1⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split

private theorem peerQuiet (s : Cpu) (live : s.ms = none) (i : Fin PeerAt.X86_64.instructions.length) :
    let t := step PeerAt.X86_64.instructions[i.val] s
    ambient t = ambient s ∧ quietRegisters t = quietRegisters s ∧ t.oracle.bits = s.oracle.bits := by
  obtain ⟨i, fit⟩ := i
  change i < 5 at fit
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl
  · change quietEffect s ⟨.imulr .q .rax (.mem {base := some .rsi}) (some 184), 7⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1328}), 7⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.ret, 1⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split

private theorem streamQuiet (s : Cpu) (live : s.ms = none) (i : Fin StreamIndex.X86_64.instructions.length) :
    let t := step StreamIndex.X86_64.instructions[i.val] s
    ambient t = ambient s ∧ quietRegisters t = quietRegisters s ∧ t.oracle.bits = s.oracle.bits := by
  obtain ⟨i, fit⟩ := i
  change i < 9 at fit
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change quietEffect s ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := 1312}), 7⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (.reg .rcx) (.imm 0x1d37a6f4e), 10⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.imulr .q .rax (.reg .rcx) none, 4⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.shift .shr .q (.reg .rax) (.imm8 5), 4⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split
  · change quietEffect s ⟨.ret, 1⟩
    check_inbound_frame live
    all_goals repeat first | (solve | rfl) | constructor | split


theorem Step.quiet {rights base s t event} (edge : Step rights base s t event) :
    ambient t = ambient s ∧ quietRegisters t = quietRegisters s ∧ t.oracle.bits = s.oracle.bits := by
  cases edge with
  | wrapper i running _ _ _ _ => exact wrapperQuiet _ running i
  | peer _ _ _ leaf =>
    cases leaf with
    | exec i running _ => exact peerQuiet _ running i
  | stream _ _ _ leaf =>
    cases leaf with
    | exec i running _ => exact streamQuiet _ running i

theorem Retires.quiet {rights base s t events} (run : Retires rights base events s t) :
    ambient t = ambient s ∧ quietRegisters t = quietRegisters s ∧ t.oracle.bits = s.oracle.bits := by
  induction run with
  | done => exact ⟨rfl,rfl,rfl⟩
  | next edge _ ih =>
    exact ⟨ih.1.trans edge.quiet.1, ih.2.1.trans edge.quiet.2.1, ih.2.2.trans edge.quiet.2.2⟩

end Libp2p.GossipInReady.X86_64
