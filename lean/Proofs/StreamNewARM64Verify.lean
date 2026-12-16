import Proofs.StreamNewARM64Return
import Proofs.StreamNewARM64Back
namespace Libp2p.StreamNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
def Finish (b : Word) (s t : State) (q : Request) :=
  ∃ u v, (if slot q = 0 then t = u else Part b s q publishPath t u) ∧
    (if slot q = 0 ∨ q.head = -1 then u = v else Part b s q backPath u v) ∧
    Live s v (b+260) ∧ v.mem = result s q ∧ Stable (Rest s q) (saved s) v.mem

theorem finish (e : CallBoundary b s q) (d : Live s t (resume b q))
    (mem : t.mem = checked s q) (args : slot q ≠ 0 → Args s t q) :
    Finish b s t q := by
  by_cases nz : slot q = 0
  · rw [resume,if_pos nz] at d
    refine ⟨t,t,by rw [if_pos nz],by rw [if_pos (.inl nz)],d,?_,?_⟩
    · rw [result,reference,if_pos nz]; exact mem
    · rw [mem]; exact slotRest e.valid s
  rw [resume,if_neg nz] at d
  obtain ⟨t0,p0,d,mem,x,y,z,row,c,v⟩ := ownerBase e d mem (args nz)
  obtain ⟨t1,p1,d,mem,x,y,z,row,c,v,w⟩ := lowFactor e d mem x y z row c v
  obtain ⟨t2,p2,d,mem,x,y,z,row,c,v,w⟩ := factor e d mem x y z row c w v
  obtain ⟨t3,p3,d,mem,x,y,z,row,c,v⟩ := owner e d mem x y z row c v w
  obtain ⟨t4,p4,d,mem,h,x,z,row,c⟩ := putFields e d mem nz (ready e) x y z row c v
  obtain ⟨t5,p5,d,mem,h,x,z,c,v⟩ := putWindows e d mem nz h x z row c
  obtain ⟨t6,p6,d,mem,x,z,c,v,f,row⟩ := baseFactor e d mem nz h x z c v
  obtain ⟨t7,p7,d,mem,x,z,c,v,f,row⟩ := highFactor e d mem nz h x z c v f row
  obtain ⟨t8,p8,d,mem,x,z,c,v,f⟩ := slotIndex e d mem nz h x z c v f row
  obtain ⟨t9,p9,d,mem,st,x,z,v,f⟩ := connect e d mem h x z c v f
  have path : Part b s q publishPath t t9 := (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append p0 p1) p2) p3) p4) p5) p6) p7) p8) p9)
  by_cases prev : q.head = -1
  · rw [follow,if_pos prev] at d
    refine ⟨t9,t9,by rw [if_neg nz]; exact path,by rw [if_pos (.inr prev)],d,?_,?_⟩
    · rw [result,reference,if_neg nz,StreamNew.link,if_pos prev]; exact mem
    · rw [mem]; exact st
  rw [follow,if_neg prev] at d
  obtain ⟨last,back,lv,eq,st'⟩ := backLink e d mem st prev x z v f
  refine ⟨t9,last,by rw [if_neg nz]; exact path,by rw [if_neg (not_or.mpr ⟨nz,prev⟩)]; exact back,lv,?_,?_⟩
  · rw [result,reference,if_neg nz,StreamNew.link,if_neg prev]; exact eq
  · rw [eq]; exact st'

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨x,app,d,mem⟩ := lookup e
  obtain ⟨y,sel,live,eq,args⟩ := selectSlot e d mem
  obtain ⟨u,v,pub,back,h,done,delta⟩ := finish e live eq args
  have st := allChanges delta
  obtain ⟨t,ret,abi,z,last⟩ := restore e h.pc h.running h.sp h.env h.regs st
    (keep0 e delta) (keep8 e delta)
  exact ⟨t,⟨x,y,u,v,start e,app,sel,pub,back,ret⟩,abi,z,last.trans done,
    by unfold Footprint; rw [last]; exact ⟨st.1,st.2.2.2⟩⟩



end Libp2p.StreamNew.ARM64
