import Proofs.FanoutMaintainX86_64Choose
import Proofs.FanoutMaintainX86_64Expire
import Proofs.FanoutMaintainX86_64Unique

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem positioned {k : Word} {n : Nat} (h : ScanAt c s t k n) : Placed c t :=
  ⟨h.peers,h.column,h.transfer,h.list,h.stack⟩

theorem rebuild (e : Boundary rights c s) (h : Filtered c s t) :
    ∃ u, Segment rights c.base t (rebuildEvents c) u ∧ Capacity c s u := by
  obtain ⟨a,one,ha⟩ := reset e h
  obtain ⟨b,two,hb⟩ := clearWalk e ha _ (Nat.le_refl _)
  obtain ⟨d,three,hd⟩ := rewind e hb
  obtain ⟨f,four,hf⟩ := walkKept e hd _ (Nat.le_refl _)
  obtain ⟨v,five,hv⟩ := stopKept e hf
  obtain ⟨u,six,hu⟩ := capacity e hv
  exact ⟨u,(((((one.append two).append three).append four).append five).append six),hu⟩

theorem verified (e : Boundary rights c s) :
    ∃ d u, Execution rights c s d u ∧ Good c s d u := by
  obtain ⟨t,lead,entry⟩ := enter e
  have start : ∃ a b, (if expired c.a.q then Segment rights c.base t (staleEvents c) b
      else Segment rights c.base t (intakeEvents c) a ∧ ScanRun rights c (c.base+120) (intake c.a.q) a b) ∧
      (¬expired c.a.q → Placed c a) ∧ Filtered c s b := by
    by_cases old : expired c.a.q
    · obtain ⟨b,run,hb⟩ := expire e entry old
      exact ⟨t,b,by rw [if_pos old]; exact run,fun bad => False.elim (bad old),hb⟩
    · obtain ⟨a,one,atA,pre⟩ := beginIntake e entry old
      obtain ⟨b,two,atB,_,away,count,contents⟩ :=
        invokeScan e atA (.inr rfl) (.inr rfl) pre.peers pre.header.1
      refine ⟨a,b,by rw [if_neg old];exact ⟨one,two⟩,fun _ => positioned atA,?_,
        Pending.active e.geometry pre old away count contents⟩
      simpa only [goal,if_neg old] using atB
  obtain ⟨a,b,filter,placed,hb⟩ := start
  obtain ⟨f,rebuildRun,cap⟩ := rebuild e hb
  by_cases need : (retained c.a.q).length < goal c.a.q
  · obtain ⟨u,one,atU,pre⟩ := choose e cap need
    obtain ⟨v,two,atV,_,away,count,items⟩ :=
      invokeScan e atU (.inl rfl) (.inl rfl) pre.inputs pre.transfer
    obtain ⟨w,three,atW,ready⟩ := setup e atV (pre.scanned e.geometry away count items)
    obtain ⟨x,y,four,five,mark⟩ := startMark e atW ready need
    obtain ⟨z,six,done⟩ := walk e mark (limit c.a.q) (Nat.le_refl _)
    obtain ⟨r,seven,atR⟩ := stop e done
    obtain ⟨l,last,abi,status,safe,out⟩ := finish e atR.toAt atR.data
    refine ⟨⟨f,u,v,w,x,y,z,r,t,a,b⟩,l,⟨lead,filter,rebuildRun,?_,last⟩,
      ⟨status,out⟩,abi,safe,placed,fun _ => positioned atU⟩
    rw [Fill,if_pos need]
    exact ⟨one,two,three,four,five,six,seven⟩
  · have atF := cap.toAt
    rw [if_neg need] at atF
    obtain ⟨l,last,abi,status,safe,out⟩ := finish e atF (cap.data.done (Nat.le_of_not_lt need))
    refine ⟨⟨f,f,f,f,f,f,f,f,t,a,b⟩,l,⟨lead,filter,rebuildRun,?_,last⟩,
      ⟨status,out⟩,abi,safe,placed,fun bad => False.elim (need bad)⟩
    rw [Fill,if_neg need]

end Libp2p.FanoutMaintain.X86_64
