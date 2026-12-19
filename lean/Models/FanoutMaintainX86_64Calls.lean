import Models.FanoutMaintainX86_64Trace

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

structure ScanRun (rights : Rights) (c : Call) (k : Word) (q : Candidates.Request) (t u : Cpu) : Prop where
  entry : Candidates.X86_64.Boundary rights c.candidates t q
  link : ret t = k
  ran : Candidates.X86_64.Run rights c.candidates t u q
  events : Candidates.X86_64.Segment rights c.candidates t (Candidates.X86_64.events c.candidates t q) u

end Libp2p.FanoutMaintain.X86_64
