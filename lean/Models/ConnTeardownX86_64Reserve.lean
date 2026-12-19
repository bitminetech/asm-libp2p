import Models.ConnTeardownHistory
import Models.ConnTeardownX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

def actionRights (rights : Rights) : ShellEvent.X86_64.Rights := ⟨rights.read,rights.write,rights.execute⟩


def marked (c : Call) (before : States c.a) :=
  writeState c.a before (c.a.connection+8) (c.a.q.flags ||| 256)

def reservedState (a : Args) (q : ActionReserve.Request) (before : States a) :=
  ActionReserve.appendRecord (writeState a) a.actions q before

structure Header (a : Args) (read : Word → Word) : Prop where
  extent : read a.actions = word a.q.capacity
  start : read (a.actions+8) = word a.q.offset
  used : read (a.actions+16) = word a.q.used

structure ActionEnvironment (rights : Rights) (c : Call) (s : Cpu) (before : States c.a) : Prop where
  header : ∀ m, marked c before (project c.a m) → Header c.a m.read64
  entry : ∀ t : Cpu, Same c s t.mem → t.ms = none → ReserveSite c t →
    marked c before (project c.a (byteView t.mem)) → ShellEvent.Valid (reservation c.a.q) →
    Header c.a (byteView t.mem).read64 → (byteView t.mem).read64 (c.frame+64) = 32 →
    (byteView t.mem).read64 (c.frame+72) = 9 → ShellEvent.X86_64.Boundary (actionRights rights) c.reserve t (reservation c.a.q)
  accepted : ShellEvent.Fits (reservation c.a.q) → ∀ m,
    reservedState c.a (reservation c.a.q) (marked c before) (project c.a m) →
    m.read64 (c.a.actions+8) = word c.a.q.offset ∧
    m.read64 (c.a.actions+16) = word (c.a.q.used+32) ∧ m.read64 (c.a.connection+24) = c.a.q.tag

structure ActionRun (rights : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : ShellEvent.X86_64.Boundary (actionRights rights) c.reserve t (reservation c.a.q)
  site : ReserveSite c t
  ran : ActionReserve.X86_64.Run (actionRights rights) c.reserve t u (reservation c.a.q)
  bound : (ActionReserve.X86_64.events c.reserve t (reservation c.a.q)).length ≤ 29

end Libp2p.ConnTeardown.X86_64
