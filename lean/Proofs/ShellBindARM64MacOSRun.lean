import Proofs.ShellBindARM64MacOSPreserve
import Proofs.ShellBindARM64MacOSDecision
namespace Libp2p.ShellBind.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


theorem start (e : Boundary b s q) (g : Grants s q) (linked : Linked b s q)
    (service : ServiceMap b s q)
    (space : q.count < 4) (act : Arrived b s q 60 v) :
    Begin b s q v := by
  have safe := act.prep.safe e
  obtain ⟨y,path,h,c,dom⟩ := chooseFamily e safe act.step act.cur
  refine ⟨y,path,?_⟩
  obtain ⟨u,lead,ip,live,held,stk,back,cur,domain,mem,arg0⟩ := openSocketStep e safe h c dom
  have args : ReadyArgs s u := arg0
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork openSocketMemOk
  obtain ⟨entry,identity⟩ := openBoundary service (prep.safe e) args stk back live ip mem
  refine ⟨u,lead,args,identity,entry,?_⟩
  have nested (post : ShellUdpSocket.ARM64.MacOS.Post) (valid : ShellUdpSocket.ARM64.MacOS.Bind.Valid post) :
      ShellUdpSocket.ARM64.MacOS.BindRun q.errnoCell (openSocketPC b) u post :=
    ShellUdpSocket.ARM64.MacOS.Bind.assemble post valid q.errnoCell (openSocketPC b) u entry
  refine nested _ ?_
  intro tls base x t ans n complete tlsEq baseEq eq
  subst tls base x
  obtain ⟨abi,out,frameOK,_⟩ := complete
  refine ⟨abi,out,?_⟩
  have keep : Kept u t := abi.1
  have change : Stable (Temporary s q) u.mem t.mem :=
    widen frameOK (service.footprint u args stk)
  have value : t.mem.read64 (frame s+96) = ans.result := by
    have key : ShellUdpSocket.ARM64.MacOS.context u = frame s+96 := args
    rw [← key];exact out.2.1
  have sp : t.sp = frame s := by
    exact abi.2.2.1.trans stk
  apply decideReply e g linked space _ ((keep.1 22 (by decide) (by decide)).trans domain) value
  exact ⟨⟨abi.2.1.trans back,abi.2.2.2,sp,held.combine keep,rfl⟩,
    cur.keep keep,thenWrite prep change⟩

theorem run (e : Boundary b s q) (g : Grants s q) (linked : Linked b s q)
    (service : ServiceMap b s q) : Executed b s q := by
  obtain ⟨x,save,h,a0,a1,a2⟩ := saveAll e
  have safe : Stable (owned s q) s.mem (initial s) := localOnly spillOk8
  obtain ⟨y,setOut,h1,c1⟩ := resultPtrStep e safe h a0 a1 a2
  obtain ⟨u,clear,h2,c2⟩ := clearStep e safe h1 c1
  have p : Prepared s q (clear6 s (initial s)) := reflStable _ _
  obtain ⟨good,count⟩ := p.current e
  obtain ⟨v,test,h3,c3,err⟩ := capacityStep e good.stable h2 c2 count
  refine ⟨v,singleAppend (singleAppend (singleAppend save setOut) clear) test,?_⟩
  by_cases full : 4 ≤ q.count
  · rw [if_pos full] at h3 ⊢
    apply failWith e (arrived h3 c3 p) err
    unfold publish
    rw [reference,if_pos full]
    rfl
  · rw [if_neg full] at h3 ⊢
    exact start e g linked service (Nat.lt_of_not_ge full) (arrived h3 c3 p)

end Libp2p.ShellBind.ARM64.MacOS
