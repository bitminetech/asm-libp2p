import UpstreamSHA.Proofs.X86_64.Memory64
import Models.RpcPartialX86_64Sites

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

open Crypto.X86_64 (byteView)

def findRights (r : Rights) : TopicFind.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

def FindEnvironment (rights : Rights) (c : Call) (s : Cpu) :=
  ∀ (f : Fields), TopicFind.Valid (query c.a.q f) → ∀ t : Cpu, Same c s t.mem → t.ms = none →
    FindSite c t → TopicFind.DataAt (byteView t.mem).read64 (byteView t.mem).read8 c.a.state (c.frame+192) (query c.a.q f) →
    TopicFind.X86_64.Boundary (findRights rights) c.find t (query c.a.q f)

structure FindRun (rights : Rights) (c : Call) (f : Fields) (t u : Cpu) : Prop where
  entry : TopicFind.X86_64.Boundary (findRights rights) c.find t (query c.a.q f)
  site : FindSite c t
  ran : TopicFind.X86_64.Run (findRights rights) c.find t u (query c.a.q f)

end Libp2p.RpcPartial.X86_64
