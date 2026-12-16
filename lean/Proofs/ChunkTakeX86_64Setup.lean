import Proofs.ChunkTakeX86_64Memory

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


structure Args (b : Val) (s t : Cpu) (q : Request) : Prop where
  pc : t.rip = b-42752
  live : t.ms = none
  memory : t.mem = saved b s q
  regs : Kept s t
  stack : t.regs.rsp = frame s
  state : t.regs.rdi = s.regs.rdi
  request : t.regs.rsi = s.regs.rsi


structure Done (b : Val) (s t : Cpu) (q : Request) : Prop where
  pc : t.rip = b+137
  live : t.ms = none
  memory : t.mem = result b s q
  regs : Kept s t
  stack : t.regs.rsp = slot s
  zero : t.regs.rax = 0#64
  footprint : Stable (owned s q) s.mem t.mem

end Libp2p.ChunkTake.X86_64
