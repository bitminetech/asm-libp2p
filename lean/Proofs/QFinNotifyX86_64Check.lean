import Proofs.QFinNotifyX86_64Memory
import Proofs.StreamRemoteFinTests
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.QFinNotify.X86_64
open Libp2p.StreamRemoteFin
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
  Located b s (path q) ∧ trace s (path q) = events b s q ∧
  (∀ o ∈ events b s q, permits r o) ∧ Preserved s (roll s (path q)) ∧
  (roll s (path q)).regs.rax = status q ∧ (roll s (path q)).mem = result s q

theorem revDest (p : Val) (q : Request) :
    word q.offset + (word q.count + p) = dest p q := by
  rw [←BitVec.add_assoc,BitVec.add_comm, destination]

theorem closedTest (q : Request) : (q.flags &&& 64#64 = 0#64) ↔ ¬closed q := by simp [closed]

end Libp2p.QFinNotify.X86_64
