import Proofs.QAckedX86_64Return

namespace Libp2p.QAcked.X86_64

open X86
open VarintLength.X86_64 (ambient)

variable [placement : Placement]

theorem serial {base : Val} {s : Cpu} {q : QStreamOf.Lookup} (e : Entry base s q) :
    ∃ f, Retires base (fullTrace base s q) s f ∧
      f.rip = returnPC s ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧ f.ms = none ∧ f.regs.rax = 0 ∧
      f.mem = referenceMemory base s q ∧ ambient f = ambient s ∧
      f.oracle.bits = s.oracle.bits ∧
      ∀ r : GPR, r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR) →
        f.regs.get r = s.regs.get r := by
  obtain ⟨t, call, lookup⟩ := call_steps e
  have entry := lookup_exact lookup
  have reached := update_steps e entry
  have restore := update_post entry
  have finished := restore_steps e restore
  refine ⟨_, ?_, return_post restore⟩
  simpa only [fullTrace, finishTrace, List.append_assoc] using call.append (reached.append finished)

end Libp2p.QAcked.X86_64
