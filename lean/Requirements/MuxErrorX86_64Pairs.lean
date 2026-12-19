import Requirements.MuxErrorX86_64Execution
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.MuxError.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def SameTrace (rights : Rights) (c : Call) (x y : Report) :=
  ConnClose.X86_64.SameTrace rights (c.inner (request c.a.q)) x y

def PublicTraceClaim : Prop := ∀ rights c s t, Entry rights c s → Entry rights c t →
  ∃ xs ys u v, Execution rights c s xs u ∧ Execution rights c t ys v ∧ SameTrace rights c xs ys

end Libp2p.MuxError.X86_64
