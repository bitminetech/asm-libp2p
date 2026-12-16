import Proofs.StreamAbortX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.StreamAbort.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



def Check (r : Rights) (b : Val) (s : Cpu) (q : Request) :=
  let u := roll s (path q)
  Located b s (path q) ∧ trace s (path q) = entry b s q ∧
  (∀ o ∈ entry b s q, permits r o) ∧ u.rip = b+160 ∧ u.ms = none ∧
  ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rsp = frame s ∧ u.mem = linked b s q ∧ Kept s u

theorem unequal (f : Flags) (a b : Val) :
    Cc.eval .ne (Flags.sub .q a b f) = !decide (a = b) := by
  change (!Cc.eval .e (Flags.sub .q a b f)) = _
  rw [OnStreamClose.X86_64.eqFlag]

theorem below (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  rw [PeerEvict.X86_64.carry]; rfl

theorem swap (a b c : Val) : a + (b + c) = b + (a + c) := by
  rw [←BitVec.add_assoc,BitVec.add_comm a b,BitVec.add_assoc]
end Libp2p.StreamAbort.X86_64
