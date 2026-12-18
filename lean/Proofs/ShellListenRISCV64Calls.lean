import Proofs.ShellListenRISCV64Encode
import Proofs.ShellListenRISCV64Finish
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {fd : Word} {tr : List Observation} {x : Machine}

theorem addressCall (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 76 v)
    (space : state.request.count < 4)
    (seen : Prefix p base stop state x tr v) (same : v.mem = x.mem)
    (fit : (ShellAddress.RISCV64.value p x (source state) (lengthPtr state)).extent.toNat ≤ 128) :
    Record p s base state stop fd x tr := by
  have c := a.cursor
  obtain ⟨m,ad,ml,sp,ctx,inp,ptr,key,input,sizePtr,output,mem⟩ :=
    doAddress b a.live c.sp c.ctx c.input c.result a.token
  let y := invoked79 base m
  have stable : Stable p s y :=
    (((ml.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl
  have pc : y.regs.get? .PC = some (addressBase base) := by
    simp only [y,invoked79,read_put]
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ addressTrace base) y :=
    seen _ _ (ad _ _ (callStep79 b ml _ _ (.done _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr pc))))))))))))
  have eq : y.mem = v.mem := mem
  have keep (r : Register) (d1 : r ≠ .PC) (d2 : r ≠ .nextPC) (d3 : r ≠ .x1) :
      y.regs.get? r = m.regs.get? r := by
    simp only [y,invoked79,prepared,read_put_other _ _ _ _ d1,read_put_other _ _ _ _ d2,read_put_other _ _ _ _ d3]
  have link : y.regs.get? .x1 = some (base+256) := by
    simp (disch := decide) only [y,invoked79,read_put_other,read_put]
    rfl
  have prep := a.prep.congr eq
  have val : ShellAddress.RISCV64.value p y (source state) (lengthPtr state) =
      ShellAddress.RISCV64.value p x (source state) (lengthPtr state) := by
    simp only [ShellAddress.RISCV64.value,Placement.view,eq,same]
  obtain ⟨w,converted,wl,wh,wkeep,code⟩ := bridge b links prep.held stable pc
    ((keep .x2 (by decide) (by decide) (by decide)).trans sp)
    ((keep .x10 (by decide) (by decide) (by decide)).trans input)
    ((keep .x12 (by decide) (by decide) (by decide)).trans output)
    ((keep .x11 (by decide) (by decide) (by decide)).trans sizePtr) link val fit
  refine ⟨y,w,segment run,eq.trans same,prep.clean,converted,commit b space wh wl ⟨?_,?_,?_,?_⟩ (fd:=fd) ?_ _⟩
  all_goals rw [wkeep.registers _ rfl,keep _ (by decide) (by decide) (by decide)];assumption

theorem sockaddrCall (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 53 v)
    (seen : Prefix p base stop state x tr v) : ∃ y w, Run p base state stop x (tr ++ sockaddrTrace base) y ∧ Cleared p s state y ∧
      Encoded p base state y w ∧ Active p s base state stop fd 57 w ∧
      readAt p w (lengthPtr state) = ShellSockaddr.resultLength state.request.address := by
  have c := a.cursor
  obtain ⟨m,ad,ml,sp,ctx,inp,ptr,key,input,output,sizePtr,mem⟩ :=
    doSockaddr b a.live c.sp c.ctx c.input c.result a.token
  let y := invoked56 base m
  have stable : Stable p s y :=
    (((ml.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl
  have pc : y.regs.get? .PC = some (sockaddrBase base) := by
    simp only [y,invoked56,read_put]
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ sockaddrTrace base) y :=
    seen _ _ (ad _ _ (callStep56 b ml _ _ (.done _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl pc))))))))))))
  have eq : y.mem = v.mem := mem
  have keep (r : Register) (d1 : r ≠ .PC) (d2 : r ≠ .nextPC) (d3 : r ≠ .x1) :
      y.regs.get? r = m.regs.get? r := by
    simp only [y,invoked56,prepared,read_put_other _ _ _ _ d1,read_put_other _ _ _ _ d2,read_put_other _ _ _ _ d3]
  have link : y.regs.get? .x1 = some (base+164) := by
    simp (disch := decide) only [y,invoked56,read_put_other,read_put]
    rfl
  have prep := a.prep.congr eq
  obtain ⟨w,converted,wl,wh,wkeep,code⟩ := encoder b links prep stable pc
    ((keep .x2 (by decide) (by decide) (by decide)).trans sp)
    ((keep .x10 (by decide) (by decide) (by decide)).trans input)
    ((keep .x11 (by decide) (by decide) (by decide)).trans output)
    ((keep .x12 (by decide) (by decide) (by decide)).trans sizePtr) link
  refine ⟨y,w,segment run,prep.clean,converted,⟨⟨wl,⟨?_,?_,?_,?_⟩,wh⟩,?_⟩,code⟩
  all_goals rw [wkeep.registers _ rfl,keep _ (by decide) (by decide) (by decide)];assumption

end Libp2p.ShellListen.RISCV64
