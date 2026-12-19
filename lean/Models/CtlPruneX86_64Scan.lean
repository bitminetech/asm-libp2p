import Models.CtlPruneX86_64Parse

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure ScanRun (rights : Rights) (c : Call) (pos : Nat) (t u : Cpu) (xs : List PbNext.Label) : Prop where
  entry : PbNext.X86_64.Boundary rights c.decoder t (next c.a.q pos)
  schedule : PbNext.Schedule (next c.a.q pos) xs
  ran : PbNext.X86_64.Run rights c.decoder t u (next c.a.q pos)
  steps : PbNext.X86_64.Segment rights c.decoder t (PbNext.X86_64.events c.decoder t (next c.a.q pos) xs) u
  src : PbNext.X86_64.ptr t = c.a.chunk pos
  io : PbNext.X86_64.arg t = c.io
  stack : t.regs.rsp = c.frame-8

end Libp2p.CtlPrune.X86_64
