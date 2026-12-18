import Proofs.QOpenedX86_64Start
import Proofs.QOpenedX86_64PathCheck
import Proofs.QOpenedX86_64PathFind
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64LookupAgreement
namespace Libp2p.QOpened.X86_64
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

local instance searchPlace : Stream.X86_64.Placement := streamPlacement

theorem search (e : Boundary r b s q) (tag : q.tag ≠ 0) (d : Live s t (b+53))
    (mem : t.mem = saved s q) (x : arg t = ptr s) (y : t.regs.rcx = q.tag) :
    ∃ u w v, Part r b s q findPath t u ∧ Piece r b s q u w .lookup ∧
      Part r b s q checkPath w v ∧
      Live s v (if localSlot q = 0 then (b+326) else (b+87)) ∧
      v.mem = looked b s q ∧ v.regs.r8 = localSlot q := by
  obtain ⟨u,part,pc,running,sp,held,memory,p0,p1,p2⟩ := stepFind e d mem (savedSafe s q) x y
  have back : ret u = (b+73) := by
    unfold ret
    rw [sp,memory]
    exact stored _ _ _
  have args : lookupArgs b s u q := ⟨⟨pc,running,sp,back,p0,p1,memory,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  have en := e.lookupEntry tag u args
  let v := invoke s (b+73) (ptr s) (frame s+72) (frame s+64) (lookupMem s q)
  let w := Stream.X86_64.finalState u q.streams
  obtain ⟨run,site,top,status,_,mem⟩ := Stream.X86_64.serial en
  have live : Live s w (b+73) := by
    refine ⟨site.trans back,status,top.trans ?_,keepChain held ?_⟩
    · rw [sp]; unfold link; bv_omega
    obtain ⟨_,env,kept⟩ := Stream.X86_64.callable_kept en
    simp only [VarintLength.X86_64.ambient, Prod.mk.injEq] at env
    exact ⟨kept .rbx (by simp [Stream.X86_64.Preserved]),kept .rbp (by simp [Stream.X86_64.Preserved]),kept .r12 (by simp [Stream.X86_64.Preserved]),kept .r13 (by simp [Stream.X86_64.Preserved]),kept .r14 (by simp [Stream.X86_64.Preserved]),kept .r15 (by simp [Stream.X86_64.Preserved]),env⟩
  have result : w.mem = looked b s q :=
    mem.trans (peerAgreement (b-81584) u v q.streams memory sp p0 p1 p2)
  obtain ⟨t,part2,d,m,h⟩ := stepCheck e live result (lookedSafe b s q) (lookupRead e)
  exact ⟨u,w,t,part,⟨args,en,run⟩,part2,d,m,h⟩

end Libp2p.QOpened.X86_64
