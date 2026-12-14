import Proofs.OutDropX86_64Spill

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem prepare19 {base : Val} {s : Cpu} (e : Entry base s) (valid : accepts (length s) (count s)) :
    Step base (prepared base s 19) (calleeState base s) (wrapperEvent base s 19) := by
  have callPC : (prepared base s 19).rip + 5#64 = resume base := by
    change (base + 94#64) + 5#64 = _
    rw [BitVec.add_assoc]
    rfl
  have target := call_target base
  have ok : canonical ((prepared base s 19).rip + 5#64 + (-47987#64)) = true := by
    rw [callPC, target]
    have canon := e.copyCanonical 0
    change canonical (callee base + 0#64) = true at canon
    rwa [BitVec.add_zero] at canon
  have addr : slot s 1 - 8#64 = frame s := by
    change (frame s + 8#64) - 8#64 = _
    rw [BitVec.add_sub_cancel]
  refine wrapperStep 19 (preparedImage e 19) e.running rfl
    ((instructionEffect19 (prepared base s 19) e.running ok).trans ?_) ?_
  · have ra : site base 19 + 5#64 = resume base := callPC
    change resume base + 18446744073709503629#64 = callee base at target
    have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    simp [effect, callEffect, prepared, calleeState, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Regs.set, Value.writeView, savedFrame, savedWords, writeSlot, ra,
      X86.step, Cpu.stopped, e.running, Operand.isMem, Op.lockIllegal, wellFormed2,
      Cpu.writeOperand, Cpu.readOperand, Cpu.getReg, Regs.get, Value.trunc, Size.mask, mask,
      Flags.subResult, sub_word valid, addr, target]
    <;> rfl
  · change (⟨site base 19, 5, none, some (slot s 1 - 8#64, 8)⟩ : Observation) = _
    rw [addr]
    rfl

theorem enterCopy {base : Val} {s : Cpu} (e : Entry base s)
    (valid : accepts (length s) (count s)) :
    Retires base ((List.range 20).map (wrapperEvent base s)) s (calleeState base s) := by
  obtain ⟨t, run, regs, mem, live, ctx, pc⟩ := precheck e
  rw [if_neg (Nat.not_lt_of_ge valid.2)] at run
  rw [if_pos valid] at pc
  have setup : Retires base ([8,9,10,11,12,13,14,15,16,17,18,19].map (wrapperEvent base s))
      (prepared base s 8) (calleeState base s) :=
    (.next (prepare8 e) (.next (prepare9 e) (.next (prepare10 e) (.next (prepare11 e) (.next (prepare12 e) (.next (prepare13 e) (.next (prepare14 e) (.next (prepare15 e) (.next (prepare16 e) (.next (prepare17 e) (.next (prepare18 e) (.next (prepare19 e valid) (.done _)))))))))))))
  exact append run (append (reserve e valid regs mem live ctx pc) setup)

end Libp2p.OutDrop.X86_64
