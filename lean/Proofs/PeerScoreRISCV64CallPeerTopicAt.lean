import Proofs.PeerScoreRISCV64PeerTopicAtCall
import Proofs.PeerScoreRISCV64PairArgs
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



def pairPath (c : Call) :=
  (pairArgsEvents c ++ [event c.base 51]) ++ (PeerTopicAt.RISCV64.trace (c.pairCall)).map pairObservation

theorem callPeerTopicAt (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 41) (fr : Frame c p s t)
    (f : File) {i : Nat} (cur : Cursor c t i)
    (hi : i < c.a.q.topicCount) {tmp : Word}
    (param : t.regs.get? .x10 = some (word (Params.paramsOffset c.a.table i)))
    (temp : t.regs.get? .x14 = some tmp) :
    ∃ u, Path c t f (pairPath c) u f ∧ Live c p s u 52 ∧ Frame c p s u ∧ Cursor c u i ∧
      slotValue c p u 160 = word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i) ∧
      u.regs.get? .x22 = some (c.a.params i) ∧
      slotValue c p u 152 = word i ∧ slotValue c p u 168 = tmp := by
  obtain ⟨a,setup,live,frame,context,arg0,arg1,arg2,params,input,second,tmpSlot⟩ := pairArgs e l fr f cur param temp
  obtain ⟨b,jump,st,k,pc,link⟩ := jump51 e lib live f
  have sp := (k.gpr .x2 (by decide) (by decide)).trans frame.sp
  have before := frame.mem k.mem (k.gpr .x2 (by decide) (by decide))
  obtain ⟨u,sub,callee,after,resume,_,mem⟩ :=
    invokePeerTopicAt e lib st before.same hi ((slotMem k.mem c p 144).trans input) ((slotMem k.mem c p 152).trans second) f pc
      ((k.gpr .x10 (by decide) (by decide)).trans arg0)
      ((k.gpr .x11 (by decide) (by decide)).trans arg1)
      ((k.gpr .x12 (by decide) (by decide)).trans arg2) sp link
  have saved : WriteSlot c p b u 160 (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i)) :=
    ⟨by decide,by decide,mem⟩
  have final := before.scratch e saved (by decide) (callee.1.registers .x2 rfl)
  have ip : u.regs.get? .PC = some (sitePC c.base 52) := resume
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
    next,saved.here e,
    (callee.1.registers .x22 rfl).trans ((k.gpr .x22 (by decide) (by decide)).trans params),
    (saved.other e (j:=152) (by decide) (by decide) (by decide)).trans ((slotMem k.mem c p 152).trans second),
    (saved.other e (j:=168) (by decide) (by decide) (by decide)).trans ((slotMem k.mem c p 168).trans tmpSlot)⟩

end Libp2p.PeerScore.RISCV64
