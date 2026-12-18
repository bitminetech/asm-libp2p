import Proofs.ShellListenARM64LinuxDecision
namespace Libp2p.ShellListen.ARM64.Linux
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
    (_service : ServiceMap b s q)
    (space : q.count < 4) (act : Arrived b s q 60 v) :
    Begin b s q v := by
  have safe := act.prep.safe e
  obtain ⟨y,path,h,c,dom⟩ := chooseFamily e safe act.step act.cur
  refine ⟨y,path,?_⟩
  apply invokeOpenSocket e (arrived h c act.prep) dom
  intro t state domain
  exact decideReply e g linked space state domain rfl

theorem run (e : Boundary b s q) (g : Grants s q) (linked : Linked b s q)
    (service : ServiceMap b s q) : Executed b s q := by
  obtain ⟨x,save,h,a0,a1,a2⟩ := saveAll e
  have safe : Stable (owned s q) s.mem (initial s) := localOnly spillOk8
  obtain ⟨y,setOut,h1,c1⟩ := resultPtrStep e safe h a0 a1 a2
  obtain ⟨u,clear,h2,c2⟩ := clearStep e safe h1 c1
  have p : Prepared s q (clear5 s (initial s)) := reflStable _ _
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

end Libp2p.ShellListen.ARM64.Linux
