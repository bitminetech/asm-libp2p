import Proofs.PeerScoreRISCV64IpCountCall
import Proofs.PeerScoreRISCV64IpArgs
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



def ipPath (c : Call) :=
  (ipArgsEvents c ++ [event c.base 129]) ++ countEvents c

theorem callIpCount (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 126) (fr : Frame c p s t)
    (f : File) (cur : Context c t)
    {total : Word} (save : slotValue c p t 112 = total) :
    ∃ u, Path c t f (ipPath c) u f ∧ Live c p s u 130 ∧ Frame c p s u ∧ Context c u ∧
      slotValue c p u 120 = count c.a.q ∧
      slotValue c p u 112 = total := by
  obtain ⟨a,setup,live,frame,context,arg0,arg1,arg2,input⟩ := ipArgs e l fr f cur save
  obtain ⟨b,jump,st,k,pc,link⟩ := jump129 e lib live f
  have sp := (k.gpr .x2 (by decide) (by decide)).trans frame.sp
  have before := frame.mem k.mem (k.gpr .x2 (by decide) (by decide))
  obtain ⟨u,sub,callee,after,resume,_,mem⟩ :=
    invokeCount e lib st before.same f pc
      ((k.gpr .x10 (by decide) (by decide)).trans arg0)
      ((k.gpr .x11 (by decide) (by decide)).trans arg1)
      ((k.gpr .x12 (by decide) (by decide)).trans arg2) sp link
  have saved : WriteSlot c p b u 120 (count c.a.q) :=
    ⟨by decide,by decide,mem⟩
  have final := before.scratch e saved (by decide) (callee.registers .x2 rfl)
  have ip : u.regs.get? .PC = some (sitePC c.base 130) := resume
  have core : Context c u := ⟨
    (callee.registers .x9 rfl).trans ((k.gpr .x9 (by decide) (by decide)).trans context.peer),
    (callee.registers .x21 rfl).trans ((k.gpr .x21 (by decide) (by decide)).trans context.now),
    (callee.registers .x24 rfl).trans ((k.gpr .x24 (by decide) (by decide)).trans context.output),
    (callee.registers .x25 rfl).trans ((k.gpr .x25 (by decide) (by decide)).trans context.state)⟩
  exact ⟨u,(Path.localSteps (setup.append jump)).append sub,final.live e after ip,final,
    core,saved.here e,
    (saved.other e (j:=112) (by decide) (by decide) (by decide)).trans ((slotMem k.mem c p 112).trans input)⟩

end Libp2p.PeerScore.RISCV64
