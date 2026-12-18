import Proofs.ShellListenRISCV64KeepSocket
import Proofs.ShellListenRISCV64V6Test
import Proofs.ShellListenRISCV64Routes
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {fd : Word}

theorem configure (b : Boundary p s base state stop) (links : Linked p s base state)
    (space : state.request.count < 4) (a : At p s base state stop 32 t)
    (value : t.regs.get? .x10 = some fd)
    (domain : t.regs.get? .x20 = some (family .linux state.request))
    (run : Prefix p base stop state u (openedTrace base) t) :
    Configure p s base state stop fd u := by
  have c := a.cursor
  obtain ⟨v,path,l,sp,ctx,input,ptr,tok,dom,mem⟩ :=
    doKeepSocket b a.live c.sp c.ctx c.input c.result domain value
  have stored : Active p s base state stop fd 33 v :=
    ⟨⟨l,⟨sp,ctx,input,ptr⟩,a.prep.congr mem⟩,tok⟩
  unfold Configure
  apply invokeListenOpt b links stored dom (run.append path)
  intro _ y _ act1 domain1
  have n := act1.cursor
  obtain ⟨w,test,wl,ws,wc,wi,wp,wt,wd,cmp,wm⟩ :=
    doV6Test b act1.live n.sp n.ctx n.input n.result act1.token domain1
  have act : Active p s base state stop fd 43 w :=
    ⟨⟨wl,⟨ws,wc,wi,wp⟩,act1.prep.congr wm⟩,wt⟩
  have edge := branch43 b wl wd cmp
  by_cases v6 : state.request.address.family = 6
  · rw [if_pos v6]
    have eq : family .linux state.request = 10#64 := by rw [family,v6];rfl
    rw [if_neg (fun ne => ne eq)] at edge
    apply invokeV6 b links (act.fallen (j:=44) rfl) (test.append edge)
    intro _ y _ more
    exact bind b links space more (tr:=[]) (fun _ _ g => g)
  · rw [if_neg v6]
    have ne : family .linux state.request ≠ 10#64 := by
      rw [family,ShellSockaddr.nativeFamily,if_neg (fun h => v6 (beq_iff_eq.mp h))]
      decide
    rw [if_pos ne] at edge
    exact bind b links space (act.jumped (j:=53)) (test.append edge)

theorem decideReply (b : Boundary p s base state stop) (links : Linked p s base state)
    (space : state.request.count < 4) (value : t.regs.get? .x10 = some fd)
    (a : At p s base state stop 31 t)
    (domain : t.regs.get? .x20 = some (family .linux state.request)) :
    Decision p s base state stop fd t := by
  have edge := branch31 b a.live value
  by_cases bad : fd.toInt < 0
  · rw [Decision,if_pos bad]
    rw [if_pos (show fd.toInt < (0#64).toInt from bad)] at edge
    have moved := a.jumped (j:=88)
    have val : (jumpAdvanced base 31 t (sitePC base 88)).regs.get? .x10 = some fd := by
      simp (disch := decide) only [jumpAdvanced,prepared,read_put_other,value]
    obtain ⟨u,path,l,sp,ptr,err,mem⟩ :=
      doOpenFailed b moved.live moved.cursor.sp moved.cursor.result val
    have h := moved.prep.congr mem
    rw [BitVec.zero_sub] at err
    refine ⟨u,h.clean,failure b h.held l sp ptr err (edge.append path) ?_⟩
    unfold published
    rw [reference,if_neg (Nat.not_le.mpr space)]
    rfl
  · rw [Decision,if_neg bad]
    rw [if_neg (show ¬fd.toInt < (0#64).toInt from bad)] at edge
    apply configure b links space (a.fallen (j:=32) rfl) _ _ edge
    all_goals simp (disch := decide) only [fallthrough,prepared,read_put_other,value,domain]

end Libp2p.ShellListen.RISCV64
