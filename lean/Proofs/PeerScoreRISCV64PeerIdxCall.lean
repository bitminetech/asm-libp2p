import Proofs.PeerScoreRISCV64PeerIdxBoundary
import Proofs.PeerIdxRISCV64Equal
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


theorem invokePeerIdx (e : Boundary c p s) (lib : Linked c p s) (st : Stable p s t)
    (h : Same c p s t)
    (input : loadWord p t (c.frame + 128) = word (PeerAt.slotOffset c.a.peers c.a.index))
    (f : File) (pc : t.regs.get? .PC = some c.peerIndex)
    (state : t.regs.get? .x10 = some c.a.state) (left : t.regs.get? .x11 = some (c.indexCall).input)
    (out : t.regs.get? .x12 = some (c.indexCall).output)
    (stack : t.regs.get? .x2 = some c.frame) (link : t.regs.get? .x1 = some (c.base+112)) :
    ∃ u, Path c t f ((PeerIdx.RISCV64.trace (c.indexCall)).map indexObservation) u f ∧
      PeerIdx.RISCV64.Stable p t u ∧ Stable p s u ∧ u.regs.get? .PC = some (c.base+112) ∧
      u.regs.get? .x10 = some 0#64 ∧
      u.mem = (storeWord p t (c.indexCall).output (word c.a.index)).mem := by
  obtain ⟨boundary,res⟩ := indexBoundary e lib st h input
  have entry : PeerIdx.RISCV64.Entry (c.indexCall) p t := by
    refine ⟨boundary,lib.index.loaded e h,lib.index.executable,?_,state,left,out,
      ⟨c.frame,stack,e.frameAligned⟩,link⟩
    change t.regs.get? .PC = some (c.peerIndex + 0#64)
    rw [BitVec.add_zero];exact pc
  obtain ⟨u,run,kept,status,mem⟩ := PeerIdx.RISCV64.closed_refinement entry.boundary entry.loaded
    entry.pc entry.stateArg entry.indexArg entry.outputArg entry.link
  have term : PeerIdx.RISCV64.TerminationClaim := PeerIdx.RISCV64.equal.termination
  obtain ⟨v,_,endPC,unique⟩ := term _ _ _ entry
  have eq := (unique _ _ run.serial).1
  rw [res] at mem
  exact ⟨u,.index run.serial,kept,st.index kept,eq.symm ▸ endPC,status,mem⟩

end Libp2p.PeerScore.RISCV64
