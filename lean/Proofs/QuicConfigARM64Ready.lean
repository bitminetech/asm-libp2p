import Proofs.QuicConfigARM64Memory
namespace Libp2p.QuicConfig.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


structure Ready (b : Word) (s t : State) (q : Request) (pc j : Nat) : Prop where
  pcEq : t.pc = b + word pc
  running : t.status = .Running
  mem : t.mem = stage s q j
  ctx : ambient t = ambient s
  regs : ∀ i, i ≠ 3#5 → t.regs.regs i = s.regs.regs i

theorem start (e : CallBoundary b s q) : Ready b s s q 0 0 :=
  ⟨by simpa [word] using e.start,e.running,rfl,rfl,fun _ _ => rfl⟩

end Libp2p.QuicConfig.ARM64
