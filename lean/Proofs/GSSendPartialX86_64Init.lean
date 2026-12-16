import Proofs.HeapFreeX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
import Proofs.GSSendPartialX86_64Memory
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem below (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q x y f) = decide (x < y) := by
  have h := OnStreamClose.X86_64.aeFlag f x y
  simp [Cc.eval,BitVec.lt_def] at h ⊢
  exact h



def AtPC (s t : Cpu) (loc : Word) (m : Mem) :=
  t.rip = loc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧ t.mem = m

def Start (s t : Cpu) (loc : Word) :=
  AtPC s t loc (spills s) ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi

structure Args (s t : Cpu) (dest resume : Word) (m : Mem) : Prop where
  pc : t.rip = dest
  live : t.ms = none
  regs : Kept s t
  stack : t.regs.rsp = frame s
  memory : t.mem = m
  state : t.regs.rdi = s.regs.rdi
  request : t.regs.rsi = s.regs.rsi
  link : ret t = resume


end Libp2p.GSSendPartial.X86_64
