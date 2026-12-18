import Proofs.StreamOpenX86_64PathCleanup
import Proofs.StreamOpenX86_64PathFields
import Proofs.StreamOpenX86_64PathLinks
import Proofs.StreamOpenX86_64PathSuccessor
import Proofs.StreamOpenX86_64PathRetire
import Proofs.StreamOpenX86_64Exit
import Proofs.StreamOpenX86_64Pack
import Proofs.HeapAllocX86_64Memory
import Proofs.StreamOpenX86_64Resume
namespace Libp2p.StreamOpen.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



def linkPath (s : Cpu) (q : Request) (m : Mem) : List Block :=
  [.code cleanupPath,.code fieldsPath,.code linksPath] ++
    (if nextIndex s q m = -1 then [] else [.code successorPath])

theorem buildPacket (e : Boundary r b s q) (nz : slot q ≠ 0) (d : Live s t (b+273))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (key : read m (frame s+64) = slot q) :
    ∃ v, Chain r b s q t v (linkPath s q m) ∧ Live s v (b+519) ∧
      v.mem = staged3 s q m ∧ ptr v = ptr s ∧ v.regs.r11 = nextPtr s q m := by
  obtain ⟨a,first,d1,m1,p1,row,conn⟩ := stepCleanup e d mem st nz (self _ m) key
  obtain ⟨h1,l1⟩ := staged1Safe s st
  change a.mem = staged1 s q m at m1
  obtain ⟨x,second,d2,m2,p2,row2⟩ := stepFields e d1 m1 h1 l1 p1 row conn
  obtain ⟨h2,l2⟩ := staged2Safe s st
  change x.mem = staged2 s q m at m2
  obtain ⟨y,third,d3,m3,p3,id,zero⟩ := stepLinks e d2 m2 h2 nz l2 p2 row2
  obtain ⟨h3,l3⟩ := staged3Safe s st
  change y.mem = staged3 s q m at m3
  change Live s y (if nextIndex s q m = -1 then (b+519) else (b+494)) at d3
  unfold linkPath nextPtr
  by_cases skip : nextIndex s q m = -1
  · rw [if_pos skip] at d3
    rw [if_pos skip,if_pos skip]
    exact ⟨y,⟨a,first,x,second,y,third,rfl⟩,d3,m3,p3,zero⟩
  · rw [if_neg skip] at d3
    rw [if_neg skip,if_neg skip]
    obtain ⟨u,part,l,eq,p,val⟩ := stepSuccessor e d3 m3 h3 l3 (nextIndex s q m) p3 id
    exact ⟨u,⟨a,first,x,second,y,third,u,part,rfl⟩,l,eq,p,val⟩

theorem dispose (e : Boundary r b s q) (rel : release q) (d : Live s t (b+273))
    (mem : t.mem = abandoned b s q) (st : Stable (Rest s q) (saved s) t.mem)
    (key : read t.mem (frame s+64) = slot q) :
    ∃ u, Chain r b s q t u (cleanupRoute q) ∧ Done b s u q := by
  rw [mem] at st key
  obtain ⟨u,path,d1,m1,p1,addr⟩ := buildPacket e rel.1 d mem st key
  have h3 := (staged3Safe s st).1
  obtain ⟨v,part,pc,running,sp,held,memory,p0,p1⟩ := stepRetire e d1 m1 h3 (nextPtr s q (abandoned b s q)) p1 addr
  have passed : v.mem = (write (disposeMem b s q) (link s) (b+534)) := memory
  have back : ret v = (b+534) := by
    unfold ret
    rw [sp,passed]
    exact stored _ _ _
  have args : disposeArgs b s v q := ⟨pc,running,sp,back,p0,p1,passed,held.2.2.2.2.2.2.2.2.2.1⟩
  have head := packetHead e rel st args
  obtain ⟨w,run,l,safe,_,eq⟩ := afterDispose e rel args held (staged4Safe s st).1
  obtain ⟨x,backPath,d2,m2⟩ := stepReturned e l rfl safe
  have ss : Stable (Rest s q) (saved s) x.mem := m2.symm ▸ safe
  have fg : write x.mem (out s) 0 = result b s q := by rw [m2,eq]; exact released b s rel
  obtain ⟨y,last,done⟩ := abort e d2 ss fg
  refine ⟨y,?_,done⟩
  unfold linkPath at path
  rw [head] at path
  unfold cleanupRoute
  rw [List.append_assoc]
  exact join path ⟨v,part,w,run,x,backPath,last⟩

end Libp2p.StreamOpen.X86_64
