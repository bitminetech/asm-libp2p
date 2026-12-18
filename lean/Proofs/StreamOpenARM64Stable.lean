import Proofs.StreamOpenARM64Calls

namespace Libp2p.StreamNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t : State} {q : Request}
theorem openStable (e : CallBoundary b s q) :
    Stable (owned s q) s.mem (result s q) := by
  obtain ⟨x,app,d,mem⟩ := lookup e
  obtain ⟨y,sel,live,eq,args⟩ := selectSlot e d mem
  obtain ⟨u,v,pub,back,h,done,delta⟩ := finish e live eq args
  have st := allChanges delta
  rw [← done]
  exact st

end Libp2p.StreamNew.ARM64

namespace Libp2p.StreamMsOut.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t : State} {q : Request}
theorem openStable (e : CallBoundary b s q) :
    Stable (owned s q) s.mem (result b s q) := by


  obtain ⟨x,r1,fx,fp,hx⟩ := first e
  obtain ⟨y,r2,hy⟩ := encoder e fx fp hx
  obtain ⟨z,r3,fz,fpz,hz⟩ := middle e hy
  obtain ⟨w,r4,hw⟩ := queue e fz fpz hz
  obtain ⟨_,_,_,mem,st,_⟩ := hw
  rw [← mem]
  exact st


end Libp2p.StreamMsOut.ARM64

namespace Libp2p.StreamPropose.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t : State} {q : Request}
theorem openStable (e : CallBoundary b s q) :
    Stable (owned s q) s.mem (result b s q) := by


  by_cases splitCase : q.proposals = 0
  · have side := splitCase
    obtain ⟨x,r1,fx,fp,hx⟩ := first e side
    obtain ⟨y,r2,hy⟩ := encoder e side fx fp hx
    obtain ⟨z,r3,fz,fpz,hz⟩ := middle e hy
    obtain ⟨w,r4,hw⟩ := gossipCall e side fz fpz hz
    obtain ⟨_,_,_,mem,st,_⟩ := hw
    rw [← mem]
    exact st
  · have side := splitCase
    obtain ⟨z,r1,fz,fpz,hz⟩ := appFirst e side
    obtain ⟨w,r2,hw⟩ := appCall e side fz fpz hz
    obtain ⟨_,_,_,mem,st,_⟩ := hw
    rw [← mem]
    exact st


end Libp2p.StreamPropose.ARM64

namespace Libp2p.StreamFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t : State} {q : Request}
theorem updateStable (e : CallBoundary b s q) (d : Live s t (b+136))
    (mem : t.mem = unlinked b s q) (h : Stable (Rest s q) (saved s) (unlinked b s q))
    (p : ptr t = ptr s) (src : arg t = arg s) :
    Stable (owned s q) s.mem (result b s q) := by
  obtain ⟨x,part,l,m,st,input,dest,num,noneVal,prior⟩ := ownerRun e d mem h p src
  by_cases skip : word (gossip q) = 0
  · rw [if_pos skip] at l
    have eq : result b s q = detached b s q := by
      unfold result reference
      rw [if_pos skip]
      rfl
    rw [← eq] at m prior
    exact allChanges prior
  · rw [if_neg skip] at l
    obtain ⟨y,g,live,done,_,_,changes⟩ := gossipRun e l m prior st input dest skip num noneVal
    exact allChanges changes

theorem openStable (e : CallBoundary b s q) :
    Stable (owned s q) s.mem (result b s q) := by

  obtain ⟨a,x,start,run1,l,m⟩ := resetReturn e
  obtain ⟨b1,y,call1,run2,l1,m1⟩ := rpcReturn e l m
  obtain ⟨c,z,call2,run3,l2,m2⟩ := proposalsReturn e l1 m1
  obtain ⟨w,part,d,mem,p,src,dest,h⟩ := restoreRun e l2 m2
  by_cases skip : word (right q) = 0
  · rw [if_pos skip] at d
    have eq : unlinked b s q = retired b s q := by simp only [unlinked,unlink,if_pos skip]
    rw [← eq] at mem h
    exact updateStable e d mem h p src
  · rw [if_neg skip] at d
    obtain ⟨u,g,l3,m3,p3,src3,h3⟩ := nextRun e d mem h p src dest skip
    exact updateStable e l3 m3 h3 p3 src3


end Libp2p.StreamFree.ARM64

namespace Libp2p.HeapFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t : State} {q : Request}
theorem openStable (e : CallBoundary b s q) :
    Stable (owned s q) s.mem (result s q) := by
  obtain ⟨u,_,h,mem⟩ := release e
  rw [← mem]
  exact h.intact

end Libp2p.HeapFree.ARM64
