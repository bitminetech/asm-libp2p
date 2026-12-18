import Proofs.ShellBindRISCV64Calls
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {fd : Word} {tr : List Observation} {x : Machine} {i j : Fin 111}

theorem At.jumped (a : At p s base state stop i t) :
    At p s base state stop j (jumpAdvanced base i t (sitePC base j)) := by
  refine ⟨a.live.jumped,⟨?_,?_,?_,?_⟩,a.prep.congr rfl⟩
  all_goals simp (disch := decide) only [jumpAdvanced,fallthrough,prepared,read_put_other,a.cursor.sp,a.cursor.ctx,a.cursor.input,a.cursor.result]

theorem Active.jumped (a : Active p s base state stop fd i t) :
    Active p s base state stop fd j (jumpAdvanced base i t (sitePC base j)) := by
  exact ⟨a.toAt.jumped,by simp (disch := decide) only [jumpAdvanced,fallthrough,prepared,read_put_other,a.token]⟩

theorem At.fallen (a : At p s base state stop i t)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    At p s base state stop j (fallthrough base i t) := by
  refine ⟨a.live.fallen next,⟨?_,?_,?_,?_⟩,a.prep.congr rfl⟩
  all_goals simp (disch := decide) only [jumpAdvanced,fallthrough,prepared,read_put_other,a.cursor.sp,a.cursor.ctx,a.cursor.input,a.cursor.result]

theorem Active.fallen (a : Active p s base state stop fd i t)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Active p s base state stop fd j (fallthrough base i t) := by
  exact ⟨a.toAt.fallen next,by simp (disch := decide) only [jumpAdvanced,fallthrough,prepared,read_put_other,a.token]⟩

theorem readName (b : Boundary p s base state stop) (links : Linked p s base state)
    (space : state.request.count < 4) (a : Active p s base state stop fd 73 t)
    (seen : Prefix p base stop state x tr t) : ReadName p s base state stop fd x tr := by
  apply invokeLocalName b links a seen
  intro res v code act lim
  have step := branch80 b act.live code
  by_cases bad : res.toInt < 0
  · rw [if_pos bad]
    rw [if_pos (show res.toInt < (0#64).toInt from bad)] at step
    have val : (jumpAdvanced base 80 v (sitePC base 96)).regs.get? .x10 = some res := by
      simp (disch := decide) only [jumpAdvanced,prepared,read_put_other,code]
    apply cleanup b links (act.jumped (j:=96)) val step
    intro m
    unfold published
    rw [reference,if_neg (Nat.not_le.mpr space)]
    rfl
  · rw [if_neg bad]
    rw [if_neg (show ¬res.toInt < (0#64).toInt from bad)] at step
    exact addressCall b links (act.fallen (j:=81) rfl) space step rfl (lim bad)

theorem bind (b : Boundary p s base state stop) (links : Linked p s base state)
    (space : state.request.count < 4) (a : Active p s base state stop fd 63 t)
    : Bind p s base state stop fd t := by
  obtain ⟨y,w,run,cleared,encoded,active,size⟩ := sockaddrCall b links a
  refine ⟨y,w,run,cleared,encoded,?_⟩
  apply invokeBindSocket b links active size (tr:=[]) (fun _ _ g => g)
  intro res v code act
  have step := branch72 b act.live code
  by_cases bad : res.toInt < 0
  · rw [if_pos bad]
    rw [if_pos (show res.toInt < (0#64).toInt from bad)] at step
    have val : (jumpAdvanced base 72 v (sitePC base 96)).regs.get? .x10 = some res := by
      simp (disch := decide) only [jumpAdvanced,prepared,read_put_other,code]
    apply cleanup b links (act.jumped (j:=96)) val step
    intro m
    unfold published
    rw [reference,if_neg (Nat.not_le.mpr space)]
    rfl
  · rw [if_neg bad]
    rw [if_neg (show ¬res.toInt < (0#64).toInt from bad)] at step
    exact readName b links space (act.fallen (j:=73) rfl) step

theorem buffers (b : Boundary p s base state stop) (links : Linked p s base state)
    (space : state.request.count < 4) (a : Active p s base state stop fd 45 t)
    (seen : Prefix p base stop state x tr t) : Buffers p s base state stop fd x tr := by
  apply invokeRecvBuf b links a seen
  intro _ v _ act
  apply invokeSendBuf b links act (tr:=[]) (fun _ _ g => g)
  intro _ y _ state
  exact bind b links space state

end Libp2p.ShellBind.RISCV64
