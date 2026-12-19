import Proofs.OnUnsubscribeX86_64Begin
import Models.OnUnsubscribeX86_64Walk

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Looking (c : Call) (s t : Cpu) (pc : Word) : Prop extends
    At c s t pc where
  fresh : Inputs c.a (view t.mem).read64 (view t.mem).read8
  untouched : Untouched c.a (view s.mem) (view t.mem)

structure Starting (c : Call) (s t : Cpu) : Prop extends
    Looking c s t (c.base+17) where
  eventPtr : t.regs.rdi = c.a.input
  statePtr : t.regs.rsi = c.a.state

structure Tracking (c : Call) (s t : Cpu) (i : Nat) (pc : Word) : Prop extends
    Looking c s t pc where
  cell : t.regs.rdi = word i
  topic : t.regs.rsi = c.a.topic i
  size : t.regs.r8 = word c.a.q.name.length
  src : t.regs.r9 = c.a.source
  count : t.regs.r10 = word (c.a.q.count - i)

structure Comparing (c : Call) (s t : Cpu) (i j : Nat) : Prop extends
    Tracking c s t i (c.base+73) where
  text : t.regs.rdx = c.a.topic i+32
  index : t.regs.rcx = word j

def selectedPC (c : Call) : Option Nat → Word
  | none => c.base+434
  | some _ => c.base+116

structure LocatedRow (c : Call) (s t : Cpu) (o : Option Nat) : Prop extends
    Looking c s t (selectedPC c o) where
  placed : ∀ i, o = some i → t.regs.rdi = word i ∧ t.regs.rsi = c.a.topic i

variable {i j : Nat}

end Libp2p.OnUnsubscribe.X86_64
