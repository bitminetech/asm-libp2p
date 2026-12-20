import Proofs.RpcMsgX86_64Invoke1
import Models.RpcMsgX86_64Invalid
import Proofs.ScoreInvalidX86_64Equal
import Proofs.RpcMsgScoreData

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


open BehaviourPenalty.X86_64 in
private theorem upperStep (t : Cpu) (i : Fin 16) (live : t.ms = none) :
    (step BehaviourPenalty.X86_64.instructions[i.val] t).xmm.hi = t.xmm.hi := by
  have choices : ∀ j : Fin 16, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide +kernel
  rcases choices i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change (step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.jcc .s 7, 2⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.vcvtsi2 true true .x1 .rax, 5⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.jmp (.rel 21), 2⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.bin .and .d (.reg .rcx) (.imm 1), 3⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.shift .shr .q (.reg .rax) (.imm8 1), 3⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.vcvtsi2 true true .x1 .rax, 5⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.varith .add .q .x1 .x1, 4⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.vmovsld .q .x0 {base := some .rdi}, 4⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.varith .add .q .x0 .x1, 4⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.vmovsst .q {base := some .rdi} .x0, 4⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl
  · change (step ⟨.ret, 1⟩ t).xmm.hi = t.xmm.hi
    first | rfl | simp only [step,Cpu.setRipChecked,Cpu.withSimd,Cpu.halt,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,if_pos True.intro] <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl

private theorem upper {b : Word} {xs : List BehaviourPenalty.X86_64.Event}
    (r : BehaviourPenalty.X86_64.Retires b xs t u) : u.xmm.hi = t.xmm.hi := by
  induction r with
  | done => rfl
  | next op _ ih =>
    cases op with
    | exec j live _ => exact ih.trans (upperStep _ j live)

theorem returnedUpper {b : Word} {q : ScoreInvalid.Request}
    (e : ScoreInvalid.X86_64.Boundary rights b t q)
    (r : ScoreInvalid.X86_64.Execution rights b t u q) (h : ScoreInvalid.active q) :
    u.xmm.hi = t.xmm.hi := by
  obtain ⟨sc,used,cfg⟩ := (ScoreInvalid.outcome q).mp h
  obtain ⟨w,prefixRun,ready⟩ := ScoreInvalid.X86_64.found e sc used cfg
  obtain ⟨v,rv,_⟩ := BehaviourPenalty.X86_64.retiresComplete _ _ (e.update h w ready)
  obtain ⟨mw,_,_,sp,ptr,src,regs⟩ := ready
  have done : ScoreInvalid.X86_64.Execution rights b t v q := by
    refine ⟨w,prefixRun,?_⟩
    rw [if_pos h]
    refine ⟨rv,?_⟩
    have val : BehaviourPenalty.X86_64.inputWord w = 1 := by
      rw [BehaviourPenalty.X86_64.inputWord,mw,src];exact e.fields.2.2.1
    rw [BehaviourPenalty.X86_64.callTrace,val,src,ptr,sp];rfl
  rw [ScoreInvalid.X86_64.unique r done,upper rv,regs.2.2.2.2.2.2.2.2.1]

theorem csrFixed (m : BitVec 32) (f : BehaviourPenalty.Exceptions) :
    (m ||| BehaviourPenalty.X86_64.stickyBits f) &&& 0xffc0#32 = m &&& 0xffc0#32 := by
  have ok : BehaviourPenalty.X86_64.stickyBits f &&& 0xffc0#32 = 0#32 := by
    unfold BehaviourPenalty.X86_64.stickyBits
    cases f.invalid <;> cases f.inexact <;> cases f.overflow <;> cases f.denormalOperand <;> decide +kernel
  rw [BitVec.and_or_distrib_right,ok,BitVec.or_zero]

end Libp2p.RpcMsg.X86_64
