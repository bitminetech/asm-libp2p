import Proofs.StreamOpenARM64PathCleanup
import Proofs.StreamOpenARM64PathFields
import Proofs.StreamOpenARM64PathLinks
import Proofs.StreamOpenARM64PathSuccessor
import Proofs.StreamOpenARM64PathRetire
import Proofs.StreamOpenARM64Exit
import Proofs.StreamOpenARM64Pack
import Proofs.StreamOpenARM64Resume
namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)



def linkPath (s : State) (q : Request) (m : Memory) : List Block :=
  [.code cleanupPath,.code fieldsPath,.code linksPath] ++
    (if nextIndex s q m = -1 then [] else [.code successorPath])

theorem buildPacket (e : CallBoundary b s q) (nz : slot q ≠ 0) (d : Live s t (b+212))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (key : Memory.read64 m (frame s+48) = slot q) :
    ∃ v, Chain b s q t v (linkPath s q m) ∧ Live s v (b+388) ∧
      v.mem = staged3 s q m ∧ ptr v = ptr s ∧ v.readReg64 .x7 = nextPtr s q m := by
  obtain ⟨a,first,d1,m1,p1,row,conn⟩ := stepCleanup e d mem st nz (Stable.refl _ m) key
  obtain ⟨h1,l1⟩ := staged1Safe s st
  change a.mem = staged1 s q m at m1
  obtain ⟨x,second,d2,m2,p2,row2⟩ := stepFields e d1 m1 h1 l1 p1 row conn
  obtain ⟨h2,l2⟩ := staged2Safe s st
  change x.mem = staged2 s q m at m2
  obtain ⟨y,third,d3,m3,p3,id,zero⟩ := stepLinks e d2 m2 h2 nz l2 p2 row2
  obtain ⟨h3,l3⟩ := staged3Safe s st
  change y.mem = staged3 s q m at m3
  change Live s y (if nextIndex s q m = -1 then (b+388) else (b+368)) at d3
  unfold linkPath nextPtr
  by_cases skip : nextIndex s q m = -1
  · rw [if_pos skip] at d3
    rw [if_pos skip,if_pos skip]
    exact ⟨y,⟨a,first,x,second,y,third,rfl⟩,d3,m3,p3,zero⟩
  · rw [if_neg skip] at d3
    rw [if_neg skip,if_neg skip]
    obtain ⟨u,part,l,eq,p,val⟩ := stepSuccessor e d3 m3 h3 l3 (nextIndex s q m) p3 id
    exact ⟨u,⟨a,first,x,second,y,third,u,part,rfl⟩,l,eq,p,val⟩

theorem dispose (e : CallBoundary b s q) (rel : release q) (d : Live s t (b+212))
    (mem : t.mem = abandoned b s q) (st : Stable (Rest s q) (saved s) t.mem)
    (key : Memory.read64 t.mem (frame s+48) = slot q) :
    ∃ u, Chain b s q t u (cleanupRoute q) ∧ Done b s u q := by
  rw [mem] at st key
  obtain ⟨u,path,d1,m1,p1,addr⟩ := buildPacket e rel.1 d mem st key
  have h3 := (staged3Safe s st).1
  obtain ⟨v,part,held,memory,p0,p1,lr⟩ := stepRetire e d1 m1 h3 (nextPtr s q (abandoned b s q)) p1 addr
  have passed : v.mem = (disposeMem b s q) := memory
  have args : disposeArgs b s v q := ⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩
  have head := packetHead e rel st args
  obtain ⟨w,run,l,safe,_,eq⟩ := afterDispose e rel args held (staged4Safe s st).1
  obtain ⟨x,backPath,d2,m2⟩ := stepReturned e l rfl safe
  have ss : Stable (Rest s q) (saved s) x.mem := m2.symm ▸ safe
  have fg : Memory.write64 x.mem (out s) 0 = result b s q := by rw [m2,eq]; exact released b s rel
  obtain ⟨y,last,done⟩ := abort e d2 ss fg
  refine ⟨y,?_,done⟩
  unfold linkPath at path
  rw [head] at path
  unfold cleanupRoute
  rw [List.append_assoc]
  exact join path ⟨v,part,w,run,x,backPath,last⟩

end Libp2p.StreamOpen.ARM64
