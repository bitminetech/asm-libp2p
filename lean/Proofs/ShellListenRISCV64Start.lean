import Models.ShellListenRISCV64Dispatch
import Proofs.ShellListenContract
import Proofs.ShellListenRISCV64Frame
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}
theorem segment {base stop : Address} {safe : Address → Prop} {s t : Machine} {es : List Observation}
    (h : ClosedExecution base stop safe s es t) : Segment base stop safe s es t :=
  ⟨h,h.schedule⟩



theorem leave (b : Boundary p s base state stop) (l : Live p s base t 96)
    (sp : t.regs.get? .x2 = some state.frame) {status : Word}
    (rc : t.regs.get? .x10 = some status) (saved : Saved p state stop t)
    {tr : List Observation} {y : Machine} (path : Prefix p base stop state y tr t) :
    ∃ u, Run p base state stop y (tr ++ leaveTrace base state) u ∧ Preserved p s state stop u ∧
      u.regs.get? .x10 = some status ∧ u.mem = t.mem := by
  have link := saved.s0
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at link
  obtain ⟨u,tail,st,pc,ra,stk,code,a,c,d,e,f,g,mem⟩ :=
    doLeave b l sp rc link saved.s1 saved.s2 saved.s3 saved.s4 saved.s5 saved.s6
  have run : ClosedExecution base stop (PeerSafe p base state stop) y (tr ++ leaveTrace base state) u :=
    path _ _ (tail _ _ (.done u (.inl pc)))
  exact ⟨u,segment run,⟨st,pc,ra.trans b.returnPointer.symm,stk,a.trans b.save9.symm,
    c.trans b.save18.symm,d.trans b.save19.symm,e.trans b.save20.symm,g.trans b.save22.symm,f.trans b.save21.symm⟩,code,mem⟩

theorem succeed (b : Boundary p s base state stop) (l : Live p s base t 95)
    (sp : t.regs.get? .x2 = some state.frame) (saved : Saved p state stop t)
    {tr : List Observation} {y : Machine} (path : Prefix p base stop state y tr t) :
    ∃ u, Run p base state stop y (tr ++ okTrace base ++ leaveTrace base state) u ∧
      Preserved p s state stop u ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  obtain ⟨v,ok,vl,vs,rc,vm⟩ := doOk b l sp
  obtain ⟨u,run,abi,val,eq⟩ := leave b vl vs rc (saved.congr vm) (path.append ok)
  exact ⟨u,run,abi,val,eq.trans vm⟩

end Libp2p.ShellListen.RISCV64
