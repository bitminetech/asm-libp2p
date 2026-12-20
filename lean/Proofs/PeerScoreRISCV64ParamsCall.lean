import Proofs.PeerScoreRISCV64ParamsBoundary
import Proofs.ParamsRISCV64Equal
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


theorem invokeParams (e : Boundary c p s) (lib : Linked c p s) (st : Stable p s t)
    (h : Same c p s t) {i : Nat} (hi : i < c.a.q.topicCount)
    (input : loadWord p t (c.frame + 144) = word i)
    (f : File) (pc : t.regs.get? .PC = some c.params)
    (state : t.regs.get? .x10 = some c.a.state) (left : t.regs.get? .x11 = some (c.parametersCall i).input)
    (out : t.regs.get? .x12 = some (c.parametersCall i).output)
    (stack : t.regs.get? .x2 = some c.frame) (link : t.regs.get? .x1 = some (c.base+156)) :
    ∃ u, Path c t f ((Params.RISCV64.trace (c.parametersCall i)).map parametersObservation) u f ∧
      Params.RISCV64.Stable p t u ∧ Stable p s u ∧ u.regs.get? .PC = some (c.base+156) ∧
      u.regs.get? .x10 = some 0#64 ∧
      (∃ v, u.regs.get? .x14 = some v) ∧
      u.mem = (storeWord p t (c.parametersCall i).output (if Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring then
        word (Params.paramsOffset c.a.table i) else 0)).mem := by
  obtain ⟨boundary,res⟩ := parametersBoundary e lib st h hi input
  have entry : Params.RISCV64.Entry (c.parametersCall i) p t := by
    refine ⟨boundary,lib.parameters.loaded e h,lib.parameters.executable,?_,state,left,out,
      ⟨c.frame,stack,e.frameAligned⟩,link⟩
    change t.regs.get? .PC = some (c.params + 0#64)
    rw [BitVec.add_zero];exact pc
  obtain ⟨u,run,kept,status,tmp,mem⟩ := Params.RISCV64.closed_refinement_with_temp entry.boundary entry.loaded
    entry.pc entry.stateArg entry.indexArg entry.outputArg entry.link
  have term : Params.RISCV64.TerminationClaim := Params.RISCV64.equal.termination
  obtain ⟨v,_,endPC,unique⟩ := term _ _ _ entry
  have eq := (unique _ _ run.serial).1
  rw [res] at mem
  exact ⟨u,.parameters run.serial,kept,st.parameters kept,eq.symm ▸ endPC,status,tmp,mem⟩

end Libp2p.PeerScore.RISCV64
