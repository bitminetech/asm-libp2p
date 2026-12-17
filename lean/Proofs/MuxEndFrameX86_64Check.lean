import Proofs.MuxEndFrameX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.MuxEndFrame.X86_64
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
  (∀ o ∈ entry b s q, permits r o) ∧ u.rip = (if matched q then b-4656 else if finish q then b-77168 else b+100) ∧ u.ms = none ∧
  ptr u = (if finish q then slot (ptr s) q else ptr s) ∧
  arg u = (if finish q then actions s else arg s) ∧ actions u = (if finish q then arg s+160 else actions s) ∧ u.regs.rsp = (if matched q ∨ finish q then frame s else s.regs.rsp-8) ∧
  u.mem = (if matched q then linked b s q else if finish q then finLink b s q else pending s q) ∧ Kept s u

theorem swap (a b c : Val) : a + (b + c) = b + (a + c) := by
  rw [←BitVec.add_assoc,BitVec.add_comm a b,BitVec.add_assoc]
end Libp2p.MuxEndFrame.X86_64
