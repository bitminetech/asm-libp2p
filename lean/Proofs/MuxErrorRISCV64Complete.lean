import Proofs.MuxErrorRISCV64Close
import Proofs.MuxErrorRISCV64Blocks
import Proofs.MuxErrorRISCV64Restore
import Requirements.MuxErrorRISCV64Execution
noncomputable section

namespace Libp2p.MuxError.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem verified (entry : Entry c p s) :
    ∃ tr u, Execution c p s tr u ∧ Good c p s u := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,ra,ha,pa,a0,_,a2,a3⟩ := enter e
  obtain ⟨b,rb,hb,mb,b0,b1,b2,b3⟩ := prepare e ha a0 a2 a3
  obtain ⟨d,rd,hd,site,same,_⟩ := toClose e hb b0 b1 b2 b3
  have untouched : Untouched c.a (view p s) (view p b) := by rw [mb]; exact pa
  obtain ⟨tr,f,rf,hf,post⟩ := invokeClose e env hd site (untouched.trans same)
  obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hf
  refine ⟨tr,u,⟨d,f,(ra.append rb).append rd,rf,ru⟩,⟨zero,?_⟩,abi,frame⟩
  change (result c p s).2 (project c.a (view p u))
  rw [mu]
  exact post


end Libp2p.MuxError.RISCV64
