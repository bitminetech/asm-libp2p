import Proofs.ShellCloseRISCV64Send
import Proofs.ShellCloseRISCV64Reload
import Proofs.ShellCloseRISCV64Advance
namespace Libp2p.ShellClose.RISCV64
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


variable {m y : Machine} {a d fd : Word} {n : Nat}

theorem closeSocket (b : Boundary p s base state stop) (l : Live p s base t 21)
    (cur : Cursor state t a d n) (val : t.regs.get? .x10 = some fd)
    (g : Good p s state stop m t) (active : fd ≠ noneSocket)
    {tr : List Observation} (seen : Prefix p base stop state y tr t) :
    ∃ u, Segment base stop (PeerSafe p base state stop) y (tr ++ sendTrace base state) u ∧
      CloseReady base fd u ∧
      ∀ v, Reply p base u v →
        ∃ z, Prefix p base stop state v (reloadTrace base state) z ∧ Live p s base z 29 ∧
          Cursor state z a d n ∧ Good p s state stop m z := by
  obtain ⟨sp,ptr,count,inc⟩ := cur
  obtain ⟨u,path,here,stk,_,num,_,desc,written⟩ := doSend b l sp ptr count inc val
  have pc : u.regs.get? .PC = some (base+100) := here.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) y (tr ++ sendTrace base state) u :=
    seen _ _ (path _ _ (.done _ (.inr pc)))
  refine ⟨u,segment run,?_,?_⟩
  · have align : state.frame.toNat%16 = 0 := by
      have lo := b.reserve
      have ok := b.stackAligned
      rw [Args.frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact lo)]
      change (state.sp.toNat - 64) % 16 = 0
      omega
    exact ⟨active,pc,desc,num,⟨state.frame,stk,align⟩,
      fetch_for_boundary b here.stable here.image (siteAt_mem 25) here.pc,
      decoded_with_extensions u (b.profile u here.stable).2 (siteAt_mem 25)⟩
  · intro v reply
    obtain ⟨preserve,unchanged,stack,resume⟩ := reply
    have resumed : Live p s base v 26 :=
      ⟨here.stable.trans preserve,Stable.codeImage unchanged here.image,resume⟩
    obtain ⟨ok,values⟩ := stashOK b g a (word n) d
    have mem : v.mem = (stash p state t a (word n) d).mem := unchanged.trans written
    obtain ⟨addr,remains,step⟩ := values.congr mem
    obtain ⟨z,back,zl,zs,za,zn,zd,restored⟩ := doReload b resumed (stack.trans stk) addr remains step
    exact ⟨z,back,zl,⟨zs,za,zn,zd⟩,ok.congr (restored.trans mem)⟩

end Libp2p.ShellClose.RISCV64
