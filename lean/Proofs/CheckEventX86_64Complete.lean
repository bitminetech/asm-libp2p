import Proofs.CheckEventX86_64Simulation
import Proofs.CheckEventX86_64Invoke
import Proofs.CheckEventX86_64Restore

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

variable {x : Cpu} {xs ys : List Gate}


theorem close (e : Entry r c s) (h : AtGate c s x t (finish (validate c.a.q)))
    (seen : Seen c.a.q (finish (validate c.a.q))) :
    ∃ u, Ending r c t u (validate c.a.q) ∧ Ready c s x u (status c.a.q) := by
  unfold status
  cases result : validate c.a.q <;> rw [result] at h seen
  case accept => exact accept e h
  case reject => exact invalid e h
  case checkAddress =>
    obtain ⟨y,first,sent⟩ := delegate e h
    obtain ⟨u,child,ready⟩ := invoke e sent ((route _).2 result) seen
    exact ⟨u,⟨y,first,child⟩,ready⟩

theorem verified (e : Entry r c s) :
    ∃ xs u, Execution r c s xs u ∧ Good c s u := by
  obtain ⟨xs,walk,_⟩ := (route c.a.q).1
  obtain ⟨x,setup,start,fr⟩ := enter e
  obtain ⟨t,body,atEnd⟩ := realize e walk ⟨[],.done _⟩ start
  obtain ⟨z,closing,ready⟩ := close e atEnd ⟨xs,walk⟩
  obtain ⟨u,cleanup,abi,value,same⟩ := restore e fr ready
  exact ⟨xs,u,⟨walk,x,t,z,setup,body,closing,cleanup⟩,value,abi,same⟩

theorem Ending.unique {v : Verdict} (h : Ending r c s t v) (k : Ending r c s u v) :
    t = u := by
  cases v
  case accept => exact segment_unique h k rfl
  case reject => exact segment_unique h k rfl
  case checkAddress =>
    obtain ⟨y,b,call⟩ := h
    obtain ⟨y',b',call'⟩ := k
    cases segment_unique b b' rfl
    exact call.unique call'

theorem Execution.unique (h : Execution r c s xs t) (k : Execution r c s ys u) : t = u := by
  obtain ⟨a,x,m,z,p,b,l,r1⟩ := h
  obtain ⟨a',x',m',z',p',b',l',r2⟩ := k
  cases a.unique (halt _ _) a'
  cases segment_unique p p' rfl
  cases segment_unique b b' rfl
  cases l.unique l'
  exact segment_unique r1 r2 rfl

theorem bounded (h : Execution r c s xs t) : Bounded c xs := by
  obtain ⟨ys,w,limit⟩ := (route c.a.q).1
  cases h.1.unique (halt _ _) w
  have body := traceBound c xs
  have first : (setupEvents c).length ≤ 2 := by exact Nat.le_of_ble_eq_true rfl
  have last : (cleanupEvents c).length ≤ 3 := by exact Nat.le_of_ble_eq_true rfl
  have cost : closingCost c (validate c.a.q) ≤ 12 := by
    cases validate c.a.q <;> exact Nat.le_of_ble_eq_true rfl
  unfold Bounded
  omega

end Libp2p.CheckEvent.X86_64
