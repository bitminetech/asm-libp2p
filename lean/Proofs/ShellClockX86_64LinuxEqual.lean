import Requirements.ShellClockX86_64LinuxEqual
import Proofs.ShellClockX86_64LinuxGo1
import Proofs.ShellClockX86_64LinuxGo2
import Proofs.ShellClockX86_64LinuxCapture
import Proofs.ShellClockX86_64LinuxExit
namespace Libp2p.ShellClock.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}

theorem assemble (post : Post) (claim : ∀ b s q t n, Preserved s t → Out s q t →
    Footprint s t → n ≤ 37 → post b s q t n) : Results post := by
  intro r b s q e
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
  by_cases ok0 : q.first = 0
  case neg =>
    rw [if_neg ok0]
    obtain ⟨t,last,abi,code,mem⟩ := err0 e back0 rc0 ok0
    refine ⟨t,last,claim _ _ _ _ _ abi ?_ (fp back0.safe mem) (by exact (show 9 ≤ 37 by decide))⟩
    have failed : linuxTick q = none := if_neg (fun h => ok0 h.1)
    unfold Out
    rw [failed]
    exact ⟨code,fun _ bad => by cases bad⟩
  rw [if_pos ok0]
  obtain ⟨v0_8,v0_16⟩ := write0 ok0
  obtain ⟨u1,step1,call1,mem1⟩ := go1 e back0 rc0 ok0 v0_8 v0_16
  obtain ⟨safe1,u1_40,u1_0⟩ := capture1 (q:=q) back0.safe mem1
  refine ⟨u1,step1,ready e (by decide) call1 safe1,?_⟩
  intro v1 reply1
  have back1 := completed (by decide) call1 safe1 reply1
  have ans1 := reply1.output
  simp only [answer] at ans1
  obtain ⟨rc1,write1⟩ := ans1
  by_cases ok1 : q.second = 0
  case neg =>
    rw [if_neg ok1]
    obtain ⟨t,last,abi,code,mem⟩ := err1 e back1 rc1 ok1
    refine ⟨t,last,claim _ _ _ _ _ abi ?_ (fp back1.safe mem) (by exact (show 28 ≤ 37 by decide))⟩
    have failed : linuxTick q = none := if_neg (fun h => ok1 h.2.1)
    unfold Out
    rw [failed]
    exact ⟨code,fun _ bad => by cases bad⟩
  rw [if_pos ok1]
  obtain ⟨v1_40,v1_0⟩ := keep1 e reply1 u1_40 u1_0
  have v1_8 := write1 ok1
  obtain ⟨u2,step2,call2,mem2⟩ := go2 e back1 rc1 ok1 v1_8
  obtain ⟨safe2,u2_40,u2_0,u2_48⟩ := capture2 (q:=q) back1.safe v1_40 v1_0 mem2
  refine ⟨u2,step2,ready e (by decide) call2 safe2,?_⟩
  intro v2 reply2
  have back2 := completed (by decide) call2 safe2 reply2
  have ans2 := reply2.output
  simp only [answer] at ans2
  obtain ⟨rc2,write2⟩ := ans2
  by_cases ok2 : q.entropy = 32
  case neg =>
    rw [if_neg ok2]
    obtain ⟨t,last,abi,code,mem⟩ := err2 e back2 rc2 ok2
    refine ⟨t,last,claim _ _ _ _ _ abi ?_ (fp back2.safe mem) (by exact (show 37 ≤ 37 by decide))⟩
    have failed : linuxTick q = none := if_neg (fun h => ok2 h.2.2)
    unfold Out
    rw [failed]
    exact ⟨code,fun _ bad => by cases bad⟩
  rw [if_pos ok2]
  obtain ⟨v2_40,v2_0,v2_48⟩ := keep2 e reply2 u2_40 u2_0 u2_48
  obtain ⟨t,last,abi,code,mem⟩ := ok e back2 rc2 ok2
  have bytes := write2 ok2
  refine ⟨t,last,claim _ _ _ _ _ abi ?_ (fp back2.safe mem) (by exact (show 37 ≤ 37 by decide))⟩
  have passed : linuxTick q = some ⟨monotonic q.sec q.nano,q.realtime,q.bytes⟩ := if_pos ⟨ok0,ok1,ok2⟩
  unfold Out
  rw [passed]
  refine ⟨code,?_⟩
  intro x hx
  cases Option.some.inj hx
  unfold Output
  rw [mem]
  exact ⟨v2_40,v2_0,v2_48,bytes⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := assemble _ (fun _ _ _ _ _ _ h _ _ => h)
  have abi : ABIClaim := assemble _ (fun _ _ _ _ _ h _ _ _ => h)
  have mem : MemoryClaim := assemble _ (fun _ _ _ _ _ _ _ h _ => h)
  have stop : TerminationClaim := assemble _ (fun _ _ _ _ _ _ _ _ h => h)
  have eff : EffectsClaim := assemble _ (fun _ _ _ _ _ a b c _ => ⟨a,b,c⟩)
  have pub : PublicTraceClaim := by
    apply assemble
    intro b s q t n _ _ _ _ y bytes sp p
    simp [go0Trace,err0Trace,go1Trace,err1Trace,go2Trace,err2Trace,okTrace,frame,sp,p,linuxTick,status]
  exact ⟨ref,abi,mem,stop,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩

end Libp2p.ShellClock.X86_64.Linux
