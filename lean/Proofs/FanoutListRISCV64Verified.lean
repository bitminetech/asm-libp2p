import Proofs.FanoutListRISCV64Unique
noncomputable section

namespace Libp2p.FanoutList.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem positioned {k : Word} (h : ScanAt c p s t k) : Placed c t :=
  ⟨h.peers,h.column,h.transfer,h.list⟩

theorem verified (e : Boundary c p s) :
    ∃ d u, Execution p c s d u ∧ Good p c s d u := by
  obtain ⟨t,lead,entry⟩ := enter e
  have reach : ∃ d, Fill p c d ∧ d.entered = t ∧
      (c.a.q.previous = 0 → Placed c d.collect) ∧ ReportAt c p s d.ready := by
    by_cases empty : c.a.q.previous = 0
    · obtain ⟨u,one,atU,pre⟩ := choose e entry empty
      obtain ⟨v,two,atV,_,away,count,items⟩ :=
        invokeScan e atU (.inl rfl) (.inl rfl) pre.inputs pre.transfer
      obtain ⟨w,three,atW,ready⟩ := setup e atV (pre.scanned e.geometry away count items)
      obtain ⟨x,y,four,five,mark⟩ := startMark e atW ready empty
      obtain ⟨z,six,done⟩ := walk e mark (limit c.a.q) (Nat.le_refl _)
      obtain ⟨b,seven,atB⟩ := stop e done empty
      refine ⟨⟨t,u,v,w,x,y,z,b,b,b⟩,?_,rfl,fun _ => positioned atU,atB⟩
      rw [Fill,if_pos empty]
      exact ⟨one,two,three,four,five,six,seven⟩
    · refine ⟨⟨t,t,t,t,t,t,t,t,t,t⟩,?_,rfl,fun bad => False.elim (empty bad),bypass entry empty⟩
      rw [Fill,if_neg empty]
  obtain ⟨d,fill,hit,aligned,point⟩ := reach
  obtain ⟨v,rep,atV,pre,hdr⟩ := publish e point
  obtain ⟨w,scan,atW,zero,away,count,items⟩ :=
    invokeScan e atV (.inr rfl) (.inr rfl) pre.inputs hdr
  obtain ⟨u,last,abi,status,safe,out⟩ :=
    finish e atW zero (pre.output e.geometry hdr away count items)
  rw [← hit] at lead
  refine ⟨{d with report := v, reported := w},u,⟨lead,?_,rep,scan,last⟩,
    ⟨status,out⟩,abi,safe,positioned atV,aligned⟩
  exact fill

end Libp2p.FanoutList.RISCV64
