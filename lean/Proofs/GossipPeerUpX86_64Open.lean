import Proofs.GossipPeerUpX86_64PathPlan
import Proofs.GossipPeerUpX86_64PathSubmit
import Proofs.GossipPeerUpX86_64PathInspect
import Proofs.HeapAllocX86_64Memory
import Proofs.GossipPeerUpX86_64Reset
namespace Libp2p.GossipPeerUp.X86_64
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



theorem configs (e : Boundary r b s q) (j : Nat) (hj : j+8 ≤ q.extent) :
    read (write (write (write (write (cleared b s q) (frame s+64) (conn q)) (frame s+72) 2) (frame s+80) 0) (frame s+88) 0) (ptr s+word j) = read (cleared b s q) (ptr s+word j) := by
  have st0 : Stable (localBytes s) (cleared b s q) (cleared b s q) := self _ _
  have st1 := wrote st0 (p:=frame s+64) (v:=conn q) (fun _ h => sub 64 (by decide) h)
  have st2 := wrote st1 (p:=frame s+72) (v:=2) (fun _ h => sub 72 (by decide) h)
  have st3 := wrote st2 (p:=frame s+80) (v:=0) (fun _ h => sub 80 (by decide) h)
  have st4 := wrote st3 (p:=frame s+88) (v:=0) (fun _ h => sub 88 (by decide) h)
  exact stackReadState e st4 j hj

def opening : List Block := resetting ++ [.code planPath,.code submitPath,.attempt,.code inspectPath]
theorem tryOpen (e : Boundary r b s q) :
    ∃ t, Chain r b s q s t opening ∧ Live s t (if opened q = 0 then (b+314) else (b+272)) ∧
      t.mem = resolveMem b s q ∧ Stable (Rest s q) (saved s q) (resolveMem b s q) ∧
      StreamOpen.Correct q.stream := by
  obtain ⟨x,path,d,mem⟩ := resetRing e
  obtain ⟨y,plan,d1,m1,p⟩ := stepPlan e d mem (clearedSafe e) e.clearedFields
  have st := packet (clearedSafe e) (conn q) 0 (by decide)
  have v12 := (configs e 1160 (by have := peerRange e.valid; omega)).trans e.clearedFields.v12
  have v13 := (configs e 1208 (by have := peerRange e.valid; omega)).trans e.clearedFields.v13
  obtain ⟨v,part,pc,running,sp,held,memory,p0,p1,p2⟩ := stepSubmit e d1 m1 st v12 v13 p
  have passed : v.mem = write (attemptMem b s q) (link s) (b+262) := by
    obtain ⟨target,tag,list,cnt,_⟩ := e.valid.gossip
    unfold attemptMem pack
    rw [target,tag,list,cnt]
    exact memory
  have back : ret v = (b+262) := by
    unfold ret
    rw [sp,passed]
    exact stored _ _ _
  have args : attemptArgs b s v q := ⟨⟨pc,running,sp,back,p0,p1,passed,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩

  obtain ⟨w,att,d2,m2,change,correct⟩ := attemptReturn e args held
  obtain ⟨t,inspect,d3,m3⟩ := stepInspect e d2 m2 change (openingValue b s q)
  obtain ⟨a,one,b',two,c,three,x0,four,eq⟩ := path
  subst x0
  exact ⟨t,⟨a,one,b',two,c,three,x,four,y,plan,v,part,w,att,t,inspect,rfl⟩,d3,m3,change,correct⟩

end Libp2p.GossipPeerUp.X86_64
