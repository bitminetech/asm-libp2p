import Proofs.CtlPruneX86_64Decode
import Models.CtlPruneX86_64Walk
import Proofs.CtlPruneBytes

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


structure Looking (c : Call) (s t : Cpu) (pos : Nat) (pc : Word) : Prop extends
    At c s t pc pos (fields c.a.q) where
  fresh : Inputs c.a (view t.mem).read64 (view t.mem).read8

structure Tracking (c : Call) (s t : Cpu) (pos i : Nat) (pc : Word) : Prop extends
    Looking c s t pos pc where
  cell : t.regs.rdi = c.a.cell i
  topic : t.regs.rsi = c.a.topic i
  size : t.regs.r8 = (fields c.a.q).size
  src : t.regs.r9 = c.a.cursor (fields c.a.q).start
  count : t.regs.r10 = word (c.a.q.count - i)

structure Comparing (c : Call) (s t : Cpu) (pos i j : Nat) : Prop extends
    Tracking c s t pos i (c.base+334) where
  text : t.regs.rdx = c.a.topic i+32
  index : t.regs.rcx = word j

def selectedPC (c : Call) : Option Nat → Word
  | none => c.base+441
  | some _ => c.base+377

structure LocatedRow (c : Call) (s t : Cpu) (pos : Nat) (o : Option Nat) : Prop extends
    Looking c s t pos (selectedPC c o) where
  placed : ∀ i, o = some i → t.regs.rdi = c.a.cell i ∧ t.regs.rsi = c.a.topic i

variable {pos i j : Nat}

end Libp2p.CtlPrune.X86_64
