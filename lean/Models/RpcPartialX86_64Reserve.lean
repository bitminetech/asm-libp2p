import UpstreamSHA.Proofs.X86_64.Memory64
import Models.RpcPartialX86_64Sites

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

open Crypto.X86_64 (byteView)

def actionRights (rights : Rights) : ShellEvent.X86_64.Rights := ⟨rights.read,rights.write,rights.execute⟩


structure Header (a : Args) (read : Word → Word) : Prop where
  extent : read a.actions = word a.q.capacity
  start : read (a.actions+8) = word a.q.first
  used : read (a.actions+16) = word a.q.count

def ActionEnvironment (rights : Rights) (c : Call) (s : Cpu) :=
  ∀ (f : Fields) (t : Cpu), Same c s t.mem → t.ms = none → ReserveSite c t →
    ShellEvent.Valid (action c.a.q f) →
    Header c.a (byteView t.mem).read64 → (byteView t.mem).read64 (c.frame+472) = word (action c.a.q f).length →
    (byteView t.mem).read64 (c.frame+480) = 20 → ShellEvent.X86_64.Boundary (actionRights rights) c.reserve t (action c.a.q f)

structure ActionRun (rights : Rights) (c : Call) (f : Fields) (t u : Cpu) : Prop where
  entry : ShellEvent.X86_64.Boundary (actionRights rights) c.reserve t (action c.a.q f)
  site : ReserveSite c t
  ran : ActionReserve.X86_64.Run (actionRights rights) c.reserve t u (action c.a.q f)
  bound : (ActionReserve.X86_64.events c.reserve t (action c.a.q f)).length ≤ 5 * (action c.a.q f).words + 19

end Libp2p.RpcPartial.X86_64
