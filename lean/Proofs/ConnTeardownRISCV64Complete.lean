import Requirements.ConnTeardownRISCV64Execution
import Proofs.ConnTeardownRISCV64Route
import Proofs.ConnTeardownRISCV64FreeCall
import Proofs.ConnTeardownRISCV64Restore
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem verified (e : Entry c p s) :
    ∃ tr u, Execution c p s tr u ∧ Good c p s u := by
  obtain ⟨h,env⟩ := e
  obtain ⟨a,b,xs,ra,rb,hb,pb,b0,b4⟩ := drainStreams h env.streams
  obtain ⟨d,ys,rd,hd,pd⟩ := routePeer h env hb pb b0 b4
  obtain ⟨f,z,rf,hf,pf⟩ := clearConnection h env.release hd pd
  obtain ⟨u,ru,abi,zero,frame,mem⟩ := finish h hf
  refine ⟨⟨xs,ys,z⟩,u,⟨a,b,d,f,ra,rb,rd,rf,ru⟩,⟨zero,?_⟩,abi,frame⟩
  rw [resultEq]
  exact (congrArg (project c.a) mem).symm ▸ pf

end Libp2p.ConnTeardown.RISCV64
