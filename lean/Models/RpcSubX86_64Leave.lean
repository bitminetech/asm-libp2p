import UpstreamSHA.Proofs.X86_64.Memory64
import Models.RpcSubX86_64Sites

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

open Crypto.X86_64 (byteView)


def RemoveEnvironment (rights : Rights) (c : Call) (s : Cpu) :=
  ∀ (i : Nat), i < c.a.q.entries.length → MeshRemove.valid (c.a.q.membership i) →
    ∀ t : Cpu, Same c s t.mem → t.ms = none → RemoveSite c (c.a.sub i) (c.a.topic i) t →
    t.mxcsr &&& 0xffc0#32 = s.mxcsr &&& 0xffc0#32 →
    MeshRemove.Inputs (byteView t.mem).read64 (c.a.sub i) (c.a.topic i) c.a.now (c.a.state+920)
      (c.a.q.membership i) → MeshRemove.X86_64.Boundary rights c.remove t (c.a.q.membership i)

abbrev LeaveTrace := List Observation

structure LeaveRun (rights : Rights) (c : Call) (i : Nat) (t u : Cpu) (xs : LeaveTrace) : Prop where
  entry : MeshRemove.X86_64.Boundary rights c.remove t (c.a.q.membership i)
  ran : MeshRemove.X86_64.Execution rights c.remove t u (c.a.q.membership i)
  events : xs = MeshRemove.X86_64.events c.remove t (c.a.q.membership i)
  site : RemoveSite c (c.a.sub i) (c.a.topic i) t

def leaveCost (_c : Call) (_i : Nat) (xs : LeaveTrace) := xs.length

end Libp2p.RpcSub.X86_64
