import Proofs.StreamNewX86_64Return
import Proofs.StreamNewX86_64Back
namespace Libp2p.StreamNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

def Finish (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ u v, (if slot q = 0 then t = u else Part r b s q publishPath t u) ∧
    (if slot q = 0 ∨ q.head = -1 then u = v else Part r b s q backPath u v) ∧
    Live s v (b+319) ∧ v.mem = result b s q ∧ Stable (Rest s q) (saved s) v.mem

theorem finish (e : Boundary r b s q) (d : Live s t (resume b q))
    (mem : t.mem = checked b s q) (args : slot q ≠ 0 → Args s t q) :
    Finish r b s t q := by
  by_cases nz : slot q = 0
  · rw [resume,if_pos nz] at d
    refine ⟨t,t,by rw [if_pos nz],by rw [if_pos (.inl nz)],d,?_,?_⟩
    · rw [result,reference,if_pos nz]; exact mem
    · rw [mem]; exact slotRest e.valid b s
  rw [resume,if_neg nz] at d
  obtain ⟨t0,p0,d,mem,x,y,z,row,c,v⟩ := owner e d mem (args nz)
  obtain ⟨t1,p1,d,mem,h,x,z,row,c⟩ := putFields e d mem nz (ready e) x y z row c v
  obtain ⟨t2,p2,d,mem,h,x,z,c,v⟩ := putWindows e d mem nz h x z row c
  obtain ⟨t3,p3,d,mem,x,z,c,v,f⟩ := slotIndex e d mem nz h x z c v
  obtain ⟨t4,p4,d,mem,st,x,z,v,f⟩ := connect e d mem h x z c v f
  have path : Part r b s q publishPath t t4 := (Segment.append (Segment.append (Segment.append (Segment.append p0 p1) p2) p3) p4)
  by_cases prev : q.head = -1
  · rw [follow,if_pos prev] at d
    refine ⟨t4,t4,by rw [if_neg nz]; exact path,by rw [if_pos (.inr prev)],d,?_,?_⟩
    · rw [result,reference,if_neg nz,StreamNew.link,if_pos prev]; exact mem
    · rw [mem]; exact st
  rw [follow,if_neg prev] at d
  obtain ⟨last,back,lv,eq,st'⟩ := backLink e d mem st prev x z v f
  refine ⟨t4,last,by rw [if_neg nz]; exact path,by rw [if_neg (not_or.mpr ⟨nz,prev⟩)]; exact back,lv,?_,?_⟩
  · rw [result,reference,if_neg nz,StreamNew.link,if_neg prev]; exact eq
  · rw [eq]; exact st'

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨x,app,d,mem⟩ := lookup e
  obtain ⟨y,sel,live,eq,args⟩ := selectSlot e d mem
  obtain ⟨u,v,pub,back,h,done,delta⟩ := finish e live eq args
  have st := allChanges delta
  obtain ⟨t,ret,abi,z,last⟩ := restore e h st
  exact ⟨t,⟨x,y,u,v,start e,app,sel,pub,back,ret⟩,abi,z,last.trans done,
    by unfold Footprint; rw [last]; exact st⟩




end Libp2p.StreamNew.X86_64
