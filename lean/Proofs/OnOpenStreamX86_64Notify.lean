import Proofs.ActionReserveX86_64Equal
import Proofs.OnOpenStreamX86_64PathRequest
import Proofs.OnOpenStreamX86_64PathCheckRoom
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Action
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

theorem notifyCall (e : Boundary r b s q) (d : Live s t (b+350)) (mem : t.mem = m)
    (st : Stable (Rest s q) (spilled s) m) (bad : failed q) (pending : Pending b s q m) :
    ∃ u w v, Part r b s q requestPath t u ∧ Piece r b s q u w .notify ∧
      Part r b s q checkRoomPath w v ∧
      Live s v (if ShellEvent.Fits (action q) then (b+394) else (b+439)) ∧
      v.mem = reserved b s q m ∧ read (write (notice s m) (link s) (b+389)) (out s+8) = word q.offset := by
  obtain ⟨u,part,pc,running,sp,held,memory,p0,p1⟩ := stepRequest e d mem st
  have passed : u.mem = write (notice s m) (link s) (b+389) := memory
  have back : ret u = (b+389) := by
    unfold ret
    rw [sp,passed]
    exact stored _ _ _
  have args : notifyArgs b s u m := ⟨pc,running,sp,back,p0,p1,passed,held.2.2.2.2.2.2.2.2.2.1⟩
  have en := e.notifyEntry bad u m pending args
  have offset := en.offsetWord
  rw [p0,passed] at offset
  let w := ShellEvent.X86_64.roll u (ShellEvent.X86_64.callSites (action q))
  obtain ⟨loc,site,status,ms,top,mw,tr⟩ := ShellEvent.X86_64.call_execution en
  have run := loc.firstReturn en.code site en.externalReturn
  rw [tr] at run
  obtain ⟨k0,k1,k2,k3,k4,k5,_,env⟩ := loc.preserved
  have live : Live s w (b+389) := by
    exact ⟨site.trans back,ms,by rw [top,sp,link]; bv_omega,
      keepChain held ⟨k0,k1,k2,k3,k4,k5,env⟩⟩
  have result : w.mem = reserved b s q m := by
    rw [show w.mem = ShellEvent.X86_64.expected u (action q) from mw,ShellEvent.X86_64.expected,p0,passed]
    rfl
  obtain ⟨v,check,d',mv⟩ := stepCheckRoom e live result (reservedSafe e st) status
  exact ⟨u,w,v,part,⟨m,args,en,run⟩,check,d',mv,offset⟩

end Libp2p.OnOpenStream.X86_64
