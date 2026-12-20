import Proofs.PeerScoreRISCV64PeerIdxCall
import Proofs.PeerScoreRISCV64IndexArgs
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



def indexPath (c : Call) :=
  (indexArgsEvents c ++ [event c.base 27]) ++ (PeerIdx.RISCV64.trace (c.indexCall)).map indexObservation

theorem callPeerIdx (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 22) (fr : Frame c p s t)
    (f : File) (cur : Context c t)
    (peer : t.regs.get? .x10 = some c.a.peer) :
    ∃ u, Path c t f (indexPath c) u f ∧ Live c p s u 28 ∧ Frame c p s u ∧ Context c u ∧
      slotValue c p u 136 = word c.a.index := by
  obtain ⟨a,setup,live,frame,context,arg0,arg1,arg2,input⟩ := indexArgs e l fr f cur peer
  obtain ⟨b,jump,st,k,pc,link⟩ := jump27 e lib live f
  have sp := (k.gpr .x2 (by decide) (by decide)).trans frame.sp
  have before := frame.mem k.mem (k.gpr .x2 (by decide) (by decide))
  rw [Args.peer,BitVec.add_comm c.a.state,BitVec.add_sub_cancel] at input
  obtain ⟨u,sub,callee,after,resume,_,mem⟩ :=
    invokePeerIdx e lib st before.same ((slotMem k.mem c p 128).trans input) f pc
      ((k.gpr .x10 (by decide) (by decide)).trans arg0)
      ((k.gpr .x11 (by decide) (by decide)).trans arg1)
      ((k.gpr .x12 (by decide) (by decide)).trans arg2) sp link
  have saved : WriteSlot c p b u 136 (word c.a.index) :=
    ⟨by decide,by decide,mem⟩
  have final := before.scratch e saved (by decide) (callee.1.registers .x2 rfl)
  have ip : u.regs.get? .PC = some (sitePC c.base 28) := resume
  have core : Context c u := ⟨
    (callee.1.registers .x9 rfl).trans ((k.gpr .x9 (by decide) (by decide)).trans context.peer),
    (callee.1.registers .x21 rfl).trans ((k.gpr .x21 (by decide) (by decide)).trans context.now),
    (callee.1.registers .x24 rfl).trans ((k.gpr .x24 (by decide) (by decide)).trans context.output),
    (callee.1.registers .x25 rfl).trans ((k.gpr .x25 (by decide) (by decide)).trans context.state)⟩
  exact ⟨u,(Path.localSteps (setup.append jump)).append sub,final.live e after ip,final,
    core,saved.here e⟩

end Libp2p.PeerScore.RISCV64
