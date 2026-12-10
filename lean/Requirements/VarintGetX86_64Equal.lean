import Proofs.VarintGetX86_64Concurrency

namespace Libp2p.VarintGet.X86_64

open X86
open VarintPut.X86_64 (applyStateWrites StateEq)

def requirements : Prop :=
  ∀ (base : Val) (s : Cpu) (bytes : List UInt8), CallInput base s bytes →
    ∃ events final,
      FirstReturn base (returnAddress s) s events final ∧ Run base s events final ∧
      final.rip = returnAddress s ∧ final.ms = none ∧ final.regs.get .rax = 0 ∧
      final.regs.get .rsp = s.regs.get .rsp + 8 ∧ preservedState final = preservedState s ∧
      final.mem = resultMemory s bytes ∧
      (∀ a, ¬Output (s.regs.get .rdx) a → final.mem.read a = s.mem.read a) ∧
      events.length ≤ 151 ∧ accesses events = callAccesses s bytes ∧
      ∀ slots : List (List PeerWrite), slots.length = events.length →
        (∀ w ∈ slots.flatten, Disjoint base events w) →
        ∃ ending, ScheduledReturn base (returnAddress s) s events ending ∧
          StateEq (applyStateWrites final slots.flatten) ending

end Libp2p.VarintGet.X86_64
