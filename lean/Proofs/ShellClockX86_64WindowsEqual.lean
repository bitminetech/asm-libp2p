import Requirements.ShellClockX86_64WindowsEqual
import Proofs.ShellClockX86_64WindowsGo1
import Proofs.ShellClockX86_64WindowsGo2
import Proofs.ShellClockX86_64WindowsGo3
import Proofs.ShellClockX86_64WindowsCapture
import Proofs.ShellClockX86_64WindowsExit
namespace Libp2p.ShellClock.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}

theorem assemble (post : Post) (claim : ∀ b s q t n, Preserved s t → Out s q t →
    Footprint s t → n ≤ 46 → post b s q t n) : Results post := by
  intro r b s q e range
  have fp {v t : Cpu} (h : Safe s v.mem) (mem : t.mem = v.mem) : Footprint s t := by
    intro p hp
    rw [mem]
    exact h.st p hp
  obtain ⟨u0,step0,call0,mem0⟩ := go0 e
  have safe0 := capture0 mem0
  refine ⟨u0,step0,ready e (by decide) call0 safe0,?_⟩
  intro v0 reply0
  have back0 := completed (by decide) call0 safe0 reply0
  have ans0 := reply0.output
  simp only [answer] at ans0
  obtain ⟨rc0,write0⟩ := ans0
  by_cases ok0 : ¬LowZero q.first
  case neg =>
    rw [if_neg ok0]
    obtain ⟨t,last,abi,code,mem⟩ := err0 e back0 rc0 ok0
    refine ⟨t,last,claim _ _ _ _ _ abi ?_ (fp back0.safe mem) (by exact (show 10 ≤ 46 by decide))⟩
    have failed : windowsTick q = none := if_neg (fun h => ok0 h.1)
    unfold Out
    rw [failed]
    exact ⟨code,fun _ bad => by cases bad⟩
  rw [if_pos ok0]
  have v0_8 := write0 ok0
  obtain ⟨u1,step1,call1,mem1⟩ := go1 e back0 rc0 ok0
  obtain ⟨safe1,u1_8⟩ := capture1 (q:=q) e back0.safe v0_8 mem1
  refine ⟨u1,step1,ready e (by decide) call1 safe1,?_⟩
  intro v1 reply1
  have back1 := completed (by decide) call1 safe1 reply1
  have ans1 := reply1.output
  simp only [answer] at ans1
  obtain ⟨rc1,write1⟩ := ans1
  by_cases ok1 : ¬LowZero q.second
  case neg =>
    rw [if_neg ok1]
    obtain ⟨t,last,abi,code,mem⟩ := err1 e back1 rc1 ok1
    refine ⟨t,last,claim _ _ _ _ _ abi ?_ (fp back1.safe mem) (by exact (show 16 ≤ 46 by decide))⟩
    have failed : windowsTick q = none := if_neg (fun h => ok1 h.2.1)
    unfold Out
    rw [failed]
    exact ⟨code,fun _ bad => by cases bad⟩
  rw [if_pos ok1]
  have v1_8 := keep1 e reply1 u1_8
  have v1_16 := write1 ok1
  obtain ⟨u2,step2,call2,mem2⟩ := go2 e back1 rc1 ok1 v1_8 v1_16 range
  obtain ⟨safe2,u2_40,u2_0⟩ := capture2 (q:=q) e back1.safe mem2
  refine ⟨u2,step2,ready e (by decide) call2 safe2,?_⟩
  intro v2 reply2
  have back2 := completed (by decide) call2 safe2 reply2
  have ans2 := reply2.output
  simp only [answer] at ans2
  obtain ⟨v2_40,v2_0⟩ := keep2 e reply2 u2_40 u2_0
  have v2_8 := ans2
  obtain ⟨u3,step3,call3,mem3⟩ := go3 e back2 v2_8
  obtain ⟨safe3,u3_40,u3_0,u3_48⟩ := capture3 (q:=q) e back2.safe v2_40 v2_0 mem3
  refine ⟨u3,step3,ready e (by decide) call3 safe3,?_⟩
  intro v3 reply3
  have back3 := completed (by decide) call3 safe3 reply3
  have ans3 := reply3.output
  simp only [answer] at ans3
  obtain ⟨rc3,write3⟩ := ans3
  by_cases ok3 : LowZero q.entropy
  case neg =>
    rw [if_neg ok3]
    obtain ⟨t,last,abi,code,mem⟩ := err3 e back3 rc3 ok3
    refine ⟨t,last,claim _ _ _ _ _ abi ?_ (fp back3.safe mem) (by exact (show 45 ≤ 46 by decide))⟩
    have failed : windowsTick q = none := if_neg (fun h => ok3 h.2.2)
    unfold Out
    rw [failed]
    exact ⟨code,fun _ bad => by cases bad⟩
  rw [if_pos ok3]
  obtain ⟨v3_40,v3_0,v3_48⟩ := keep3 e reply3 u3_40 u3_0 u3_48
  obtain ⟨t,last,abi,code,mem⟩ := ok e back3 rc3 ok3
  have bytes := write3 ok3
  refine ⟨t,last,claim _ _ _ _ _ abi ?_ (fp back3.safe mem) (by exact (show 46 ≤ 46 by decide))⟩
  have passed : windowsTick q = some ⟨windowsUs q.sec q.nano,windowsUnix q.realtime,q.bytes⟩ := if_pos ⟨ok0,ok1,ok3⟩
  unfold Out
  rw [passed]
  refine ⟨code,?_⟩
  intro x hx
  cases Option.some.inj hx
  unfold Output
  rw [mem]
  exact ⟨v3_40,v3_0,v3_48,bytes⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := assemble _ (fun _ _ _ _ _ _ h _ _ => h)
  have abi : ABIClaim := assemble _ (fun _ _ _ _ _ h _ _ _ => h)
  have mem : MemoryClaim := assemble _ (fun _ _ _ _ _ _ _ h _ => h)
  have stop : TerminationClaim := assemble _ (fun _ _ _ _ _ _ _ _ h => h)
  have eff : EffectsClaim := assemble _ (fun _ _ _ _ _ a b c _ => ⟨a,b,c⟩)
  have pub : PublicTraceClaim := by
    apply assemble
    intro b s q t n _ _ _ _ y bytes sp p
    simp [go0Trace,err0Trace,go1Trace,err1Trace,go2Trace,go3Trace,err3Trace,okTrace,frame,link,sp,p,windowsTick,status]
  exact ⟨ref,abi,mem,stop,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellClock.X86_64.Windows
