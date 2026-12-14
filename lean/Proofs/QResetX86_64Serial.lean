import Proofs.QResetX86_64Return
import Requirements.QResetX86_64Equal

namespace Libp2p.QReset.X86_64

open X86
open VarintLength.X86_64 (ambient)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

theorem execute {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    ∃ t, Retires base (fullTrace base s q) s t ∧ t.regs.rax = status q ∧
      t.mem = finalMemory base s q ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧ ambient t = ambient s ∧
      t.oracle.bits = s.oracle.bits ∧
      ∀ r : GPR, ¬ Clobbered r → t.regs.get r = s.regs.get r := by
  obtain ⟨mid, call, result, ret, sp, running, mem, same, oracle, preserve⟩ := reserve_linked e
  obtain ⟨t, finish, pc, rsp, live, status, memory, air, bits, keep⟩ :=
    execute_return e ret sp running result mem
  refine ⟨t, append (append (prefix_run e) call) finish, status, memory.trans (complete_memory e),
    pc, rsp, live, air.trans same, bits.trans oracle, ?_⟩
  intro r saved
  have tail : r ∉ [GPR.rdx, .rcx, .rsp] := by cases r <;> simp_all [Clobbered]
  have leafSide : ¬ QEvent.X86_64.Clobbers r := by cases r <;> simp_all [Clobbered, QEvent.X86_64.Clobbers]
  have prefixSide : (callState base s q).regs.get r = s.regs.get r := by
    cases r <;> simp_all [Clobbered] <;> rfl
  exact (keep r tail).trans ((preserve r leafSide).trans prefixSide)

end Libp2p.QReset.X86_64
