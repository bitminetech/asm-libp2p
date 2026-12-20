import Proofs.PeerScoreRISCV64PeerTopicAtBoundary
import Proofs.PeerTopicAtRISCV64Equal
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


theorem invokePeerTopicAt (e : Boundary c p s) (lib : Linked c p s) (st : Stable p s t)
    (h : Same c p s t) {i : Nat} (hi : i < c.a.q.topicCount)
    (peer : loadWord p t (c.frame + 144) = word c.a.index)
    (input : loadWord p t (c.frame + 152) = word i)
    (f : File) (pc : t.regs.get? .PC = some c.cell)
    (state : t.regs.get? .x10 = some c.a.state) (left : t.regs.get? .x11 = some (c.pairCall).input)
    (out : t.regs.get? .x12 = some (c.pairCall).output)
    (stack : t.regs.get? .x2 = some c.frame) (link : t.regs.get? .x1 = some (c.base+208)) :
    ∃ u, Path c t f ((PeerTopicAt.RISCV64.trace (c.pairCall)).map pairObservation) u f ∧
      PeerTopicAt.RISCV64.Stable p t u ∧ Stable p s u ∧ u.regs.get? .PC = some (c.base+208) ∧
      u.regs.get? .x10 = some 0#64 ∧
      u.mem = (storeWord p t (c.pairCall).output (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i))).mem := by
  obtain ⟨boundary,res⟩ := pairBoundary e lib st h hi peer input
  have entry : PeerTopicAt.RISCV64.Entry (c.pairCall) p t := by
    refine ⟨boundary,lib.pair.loaded e h,lib.pair.executable,?_,state,left,out,
      ⟨c.frame,stack,e.frameAligned⟩,link⟩
    change t.regs.get? .PC = some (c.cell + 0#64)
    rw [BitVec.add_zero];exact pc
  obtain ⟨u,run,kept,status,mem⟩ := PeerTopicAt.RISCV64.closed_refinement entry.boundary entry.loaded
    entry.pc entry.stateArg entry.indexArg entry.outputArg entry.link
  have term : PeerTopicAt.RISCV64.TerminationClaim := PeerTopicAt.RISCV64.equal.termination
  obtain ⟨v,_,endPC,unique⟩ := term _ _ _ entry
  have eq := (unique _ _ run.serial).1
  rw [res] at mem
  exact ⟨u,.pair run.serial,kept,st.pair kept,eq.symm ▸ endPC,status,mem⟩

end Libp2p.PeerScore.RISCV64
