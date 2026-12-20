import Models.MplexFrameHistory
import Models.MplexFrameX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

def findRights (rights : Rights) : MuxFind.X86_64.Rights := ⟨rights.read,rights.write,rights.execute⟩


def FindEnvironment (rights : Rights) (c : Call) (s : Cpu) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → FindSite c t →
    preparedState c.a (byteView s.mem) (project c.a (byteView t.mem)) →
    QueryData c.a c.frame (byteView t.mem) → MuxFind.X86_64.Boundary (findRights rights) c.find t (query c.a.q)

structure FindRun (rights : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : MuxFind.X86_64.Boundary (findRights rights) c.find t (query c.a.q)
  site : FindSite c t
  input : QueryData c.a c.frame (byteView t.mem)
  ran : MuxFind.X86_64.Run (findRights rights) c.find t u (query c.a.q)
  bound : (MuxFind.X86_64.events c.find t (query c.a.q)).length ≤ 13 * c.a.q.chain.length + 10

end Libp2p.MplexFrame.X86_64
