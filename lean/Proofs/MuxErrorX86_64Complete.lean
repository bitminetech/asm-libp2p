import Proofs.MuxErrorX86_64Close
import Proofs.MuxErrorX86_64Blocks
import Proofs.MuxErrorX86_64Restore
import Requirements.MuxErrorX86_64Execution

namespace Libp2p.MuxError.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem verified (entry : Entry rights c s) :
    ∃ tr u, Execution rights c s tr u ∧ Good c s u := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,ra,ha,pa,a0,_,a2,a3⟩ := enter e
  obtain ⟨b,rb,hb,mb,b0,b1,b2,b3⟩ := prepare e ha a0 a2 a3
  obtain ⟨d,rd,hd,site,same,_⟩ := toClose e hb b0 b1 b2 b3
  have untouched : Untouched c.a (view s.mem) (view b.mem) := by rw [mb]; exact pa
  obtain ⟨tr,f,rf,hf,post⟩ := invokeClose e env hd site (untouched.trans same)
  obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hf
  refine ⟨tr,u,⟨d,f,(ra.append rb).append rd,rf,ru⟩,⟨zero,?_⟩,abi,frame⟩
  change (result c s).2 (project c.a (view u.mem))
  rw [mu]
  exact post


end Libp2p.MuxError.X86_64
