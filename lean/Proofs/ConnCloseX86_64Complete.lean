import Proofs.ConnCloseX86_64Active
import Proofs.ConnCloseX86_64Restore

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem verified (entry : Entry rights c s) :
    ∃ tr u, Execution rights c s tr u ∧ Good c s u := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,ra,ha,pa,a0,a1,a2,a3⟩ := enter e
  have sel : Unchanged (view s.mem) (view a.mem) (c.a.input+8) 8 :=
    fun _ hx => pa _ (Args.readable e.geometry .selected hx)
  have header : Unchanged (view s.mem) (view a.mem) c.a.connection 8 :=
    fun _ hx => pa _ (Args.readable e.geometry .header hx)
  obtain ⟨b,rb,hb,mb,b0,b1,b2,b3,b5⟩ := select e ha a0 a1 a2 a3
    (sel.whole.trans (initialData e).selected) (header.whole.trans (initialData e).header)
  by_cases live : active c.a.q
  · obtain ⟨n,rn,hn,mn,n0,n1,n2,n3⟩ := skipPhaseNo e hb b5 ((phaseTest _).mpr live)
    obtain ⟨log,w,rw',hw,post⟩ := transition e env live hn (n0.trans b0) (n1.trans b1)
      (n2.trans b2) (n3.trans b3) (by rw [mn,mb];exact pa)
    obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hw
    refine ⟨some log,u,⟨n,w,(ra.append rb).append rn,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
    · rw [RouteRun,if_pos live]
      exact ⟨log,rfl,rw'⟩
    · change (result c s).2 (project c.a (view u.mem))
      rw [mu]
      unfold result reference
      rw [if_pos live]
      exact post
  · have reject : 6#64 ≤ phase c.a.q - 1 := BitVec.not_lt.mp (mt (phaseTest _).mp live)
    obtain ⟨n,rn,hn,mn⟩ := skipPhaseYes e hb b5 reject
    obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hn
    refine ⟨none,u,⟨n,n,(ra.append rb).append rn,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
    · rw [RouteRun,if_neg live]
      exact ⟨rfl,rfl⟩
    · change (result c s).2 (project c.a (view u.mem))
      rw [mu,mn,mb]
      unfold result reference
      rw [if_neg live]
      exact funext fun x => (pa x.val x.property).symm


end Libp2p.ConnClose.X86_64
