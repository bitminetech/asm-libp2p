import Proofs.MuxErrorARM64Close
import Proofs.MuxErrorARM64Blocks
import Proofs.MuxErrorARM64Restore
import Requirements.MuxErrorARM64Execution

namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem verified (entry : Entry c s) :
    ∃ tr u, Execution c s tr u ∧ Good c s u := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,ra,ha,pa,a0,_,a2,a3⟩ := enter e
  obtain ⟨b,rb,hb,mb,b0,b1,b2,b3⟩ := prepare e ha a0 a2 a3
  obtain ⟨d,rd,hd,site,same,_⟩ := toClose e hb b0 b1 b2 b3
  have untouched : Untouched c.a s.mem b.mem := by rw [mb]; exact pa
  obtain ⟨tr,f,rf,hf,post⟩ := invokeClose e env hd site (untouched.trans same)
  obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hf
  refine ⟨tr,u,⟨d,f,(ra.append rb).append rd,rf,ru⟩,⟨zero,?_⟩,abi,frame⟩
  change (result c s).2 (project c.a u.mem)
  rw [mu]
  exact post


end Libp2p.MuxError.ARM64
