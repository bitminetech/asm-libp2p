import Proofs.OnStreamCloseX86_64Ready
import Proofs.ChunkTakeX86_64Restore

namespace Libp2p.ChunkTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem below (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q x y f) = decide (x < y) := by
  have h := OnStreamClose.X86_64.aeFlag f x y
  simp [Cc.eval,BitVec.lt_def] at h ⊢
  exact h

def Held (s t : Cpu) (q : Request) (pc a d n : Word) :=
  t.rip = pc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
    t.regs.rcx = chunk s.regs.rdi q ∧ t.regs.r10 = q.sent ∧ t.regs.r11 = count q ∧
    t.regs.r8 = a ∧ t.regs.rdx = d ∧ t.regs.rax = n

end Libp2p.ChunkTake.X86_64
