import Proofs.ShellAcceptPendingRISCV64Source
import Proofs.ShellAcceptPendingRISCV64Bridge
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open ShellAddress.RISCV64 (value)

theorem convert (b : Boundary p s base state stop) (links : Linked p s base state)
    (space : 56 ≤ state.request.room) (h : Held p s state stop state.request v)
    (l : Live p s base v 47) {j : Nat} (c : Chosen state j v)
    {d : Reply} (token : v.regs.get? .x22 = some d.result)
    (old : value p v (source state) (lengthPtr state) = d.peer) (fit : d.peer.extent.toNat ≤ 128) :
    ∃ a w, Run p base state stop v (clearTrace base state state.request ++ addressTrace base) a ∧
      a.mem = (cleared p state v).mem ∧ Converted p base state state.request d.peer a w ∧
      Live p s base w 55 ∧ Held p s state stop state.request w ∧ Chosen state j w ∧
      w.regs.get? .x22 = some d.result := by
  obtain ⟨t,seen,tl,ts,tc,te,tf,tj,tp,tk,tm⟩ :=
    doClear b l b.valid rfl space c.sp c.ctx c.events c.listener c.slot c.dest token
  have kept : Retained p state v v := fun _ _ => rfl
  have clean := h
  have clean := Held.writeRecord b clean space 24 (by decide) (by decide) 0
  have kept := retainEvent b kept space 24 (by decide) (by decide)
  have clean := Held.writeRecord b clean space 32 (by decide) (by decide) 0
  have kept := retainEvent b kept space 32 (by decide) (by decide)
  have clean := Held.writeRecord b clean space 40 (by decide) (by decide) 0
  have kept := retainEvent b kept space 40 (by decide) (by decide)
  have clean := Held.writeRecord b clean space 48 (by decide) (by decide) 0
  have kept := retainEvent b kept space 48 (by decide) (by decide)

  have held := clean.congr tm
  have eq := (kept.congr tm).valueEq.trans old
  obtain ⟨m,ad,ml,sp,ctx,ev,fd,sl,ptr,key,input,sizePtr,output,mem⟩ :=
    doAddress b tl (q := state.request) ts tc te tf tj tp tk
  let a := invoked54 base m
  have stable : Stable p s a :=
    (((ml.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl
  have pc : a.regs.get? .PC = some (addressBase base) := by
    simp only [a,invoked54,read_put]
  have run : ClosedExecution base stop (PeerSafe p base state stop) v
      (clearTrace base state state.request ++ addressTrace base) a :=
    seen _ _ (ad _ _ (callStep54 b ml _ _ (.done _ (.inr (.inr (.inr pc))))))
  have ae : a.mem = t.mem := mem
  have val : value p a (source state) (lengthPtr state) = d.peer := by
    simpa only [value,Placement.view,ae] using eq
  have keep (r : Register) (d1 : r ≠ .PC) (d2 : r ≠ .nextPC) (d3 : r ≠ .x1) :
      a.regs.get? r = m.regs.get? r := by
    simp only [a,invoked54,prepared,read_put_other _ _ _ _ d1,read_put_other _ _ _ _ d2,read_put_other _ _ _ _ d3]
  have link : a.regs.get? .x1 = some (base+220) := by
    simp (disch := decide) only [a,invoked54,read_put_other,read_put]
    rfl
  obtain ⟨w,converted,wl,wh,wkeep,_⟩ := bridge b links (held.congr ae) stable space pc
    ((keep .x2 (by decide) (by decide) (by decide)).trans sp)
    ((keep .x10 (by decide) (by decide) (by decide)).trans input)
    ((keep .x12 (by decide) (by decide) (by decide)).trans output)
    ((keep .x11 (by decide) (by decide) (by decide)).trans sizePtr) link val fit

  refine ⟨a,w,segment run,ae.trans tm,converted,wl,wh,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  all_goals rw [wkeep.registers _ rfl,keep _ (by decide) (by decide) (by decide)];assumption

end Libp2p.ShellAcceptPending.RISCV64
