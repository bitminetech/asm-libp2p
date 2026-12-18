import Proofs.HeapAllocX86_64Equal
import Proofs.OnOpenStreamX86_64PathPrepare
import Proofs.OnOpenStreamX86_64PathReserve
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64HeapMemory
namespace Libp2p.OnOpenStream.X86_64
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

theorem allocateCall (e : Boundary r b s q) (ok : online q) (d : Live s t (b+120))
    (mem : t.mem = connected b s q) (input : ptr t = ptr s) :
    ∃ u w v, Part r b s q preparePath t u ∧ Piece r b s q u w .allocate ∧
      Part r b s q reservePath w v ∧
      Live s v (if allocation q = 0 then (b+350) else (b+191)) ∧
      v.mem = allocate b s q ∧ out v = allocation q := by
  obtain ⟨u,part,pc,running,sp,held,memory,p0,p1,p2⟩ := stepPrepare e d mem (connectedSafe b s q) input
  have passed : u.mem = write (allocMem b s q) (link s) (b+177) := memory
  have back : ret u = (b+177) := by
    unfold ret
    rw [sp,passed]
    exact stored _ _ _
  have args : allocateArgs b s u q := ⟨⟨pc,running,sp,back,p0,p1,passed,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  have en := e.allocateEntry ok u args
  obtain ⟨w,run,abi,_,mw,_⟩ := HeapAlloc.X86_64.verified en
  have live : Live s w (b+177) := by
    obtain ⟨kept,site,top,status⟩ := abi
    exact ⟨site.trans back,status,by rw [top,sp,link,BitVec.sub_add_cancel],keepChain held kept⟩
  have result : w.mem = allocate b s q := by
    rw [mw,HeapAlloc.X86_64.result,passed]
    change HeapAlloc.expected write (ptr u) (out u) _ _ = _
    change ptr u = ptr s at p0
    change out u = frame s+72 at p2
    rw [p0,p2]
    rfl
  obtain ⟨v,reserve,d',final,h⟩ := stepReserve e live result (allocatedSafe e ok) (allocatedRead e ok)
  exact ⟨u,w,v,part,⟨args,en,run⟩,reserve,d',final,h⟩

end Libp2p.OnOpenStream.X86_64
