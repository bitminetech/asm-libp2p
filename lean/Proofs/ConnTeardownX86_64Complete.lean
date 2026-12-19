import Requirements.ConnTeardownX86_64Execution
import Proofs.ConnTeardownX86_64Route
import Proofs.ConnTeardownX86_64FreeCall
import Proofs.ConnTeardownX86_64Restore

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem verified (e : Entry rights c s) :
    ∃ tr u, Execution rights c s tr u ∧ Good c s u := by
  obtain ⟨h,env⟩ := e
  obtain ⟨a,b,xs,ra,rb,hb,pb,b0,b4⟩ := drainStreams h env.streams
  obtain ⟨d,ys,rd,hd,pd⟩ := routePeer h env hb pb b0 b4
  obtain ⟨f,z,rf,hf,pf⟩ := clearConnection h env.release hd pd
  obtain ⟨u,ru,abi,zero,frame,mem⟩ := finish h hf
  refine ⟨⟨xs,ys,z⟩,u,⟨a,b,d,f,ra,rb,rd,rf,ru⟩,⟨zero,?_⟩,abi,frame⟩
  rw [resultEq]
  exact (congrArg (project c.a) mem).symm ▸ pf

end Libp2p.ConnTeardown.X86_64
