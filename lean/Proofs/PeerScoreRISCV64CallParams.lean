import Proofs.PeerScoreRISCV64ParamsCall
import Proofs.PeerScoreRISCV64ParamArgs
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



def paramPath (c : Call) (i : Nat) :=
  (paramArgsEvents c ++ [event c.base 38]) ++ (Params.RISCV64.trace (c.parametersCall i)).map parametersObservation

theorem callParams (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 33) (fr : Frame c p s t)
    (f : File) {i : Nat} (cur : Cursor c t i)
    (hi : i < c.a.q.topicCount) :
    ∃ u, Path c t f (paramPath c i) u f ∧ Live c p s u 39 ∧ Frame c p s u ∧ Cursor c u i ∧
      slotValue c p u 152 = (if Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring then
          word (Params.paramsOffset c.a.table i) else 0) ∧
      (∃ v, u.regs.get? .x14 = some v) := by
  obtain ⟨a,setup,live,frame,context,arg0,arg1,arg2,input⟩ := paramArgs e l fr f cur
  obtain ⟨b,jump,st,k,pc,link⟩ := jump38 e lib live f
  have sp := (k.gpr .x2 (by decide) (by decide)).trans frame.sp
  have before := frame.mem k.mem (k.gpr .x2 (by decide) (by decide))
  obtain ⟨u,sub,callee,after,resume,_,temp,mem⟩ :=
    invokeParams e lib st before.same hi ((slotMem k.mem c p 144).trans input) f pc
      ((k.gpr .x10 (by decide) (by decide)).trans arg0)
      ((k.gpr .x11 (by decide) (by decide)).trans arg1)
      ((k.gpr .x12 (by decide) (by decide)).trans arg2) sp link
  have saved : WriteSlot c p b u 152 ((if Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring then
          word (Params.paramsOffset c.a.table i) else 0)) :=
    ⟨by decide,by decide,mem⟩
  have final := before.scratch e saved (by decide) (callee.1.registers .x2 rfl)
  have ip : u.regs.get? .PC = some (sitePC c.base 39) := resume
  have core : Context c u := ⟨
    (callee.1.registers .x9 rfl).trans ((k.gpr .x9 (by decide) (by decide)).trans context.peer),
    (callee.1.registers .x21 rfl).trans ((k.gpr .x21 (by decide) (by decide)).trans context.now),
    (callee.1.registers .x24 rfl).trans ((k.gpr .x24 (by decide) (by decide)).trans context.output),
    (callee.1.registers .x25 rfl).trans ((k.gpr .x25 (by decide) (by decide)).trans context.state)⟩
  have next : Cursor c u i := ⟨core,
    (callee.1.registers .x18 rfl).trans ((k.gpr .x18 (by decide) (by decide)).trans context.index),
    (callee.1.registers .x19 rfl).trans ((k.gpr .x19 (by decide) (by decide)).trans context.topic),
    (callee.1.registers .x20 rfl).trans ((k.gpr .x20 (by decide) (by decide)).trans context.limit)⟩
  exact ⟨u,(Path.localSteps (setup.append jump)).append sub,final.live e after ip,final,
    next,saved.here e,temp⟩

end Libp2p.PeerScore.RISCV64
