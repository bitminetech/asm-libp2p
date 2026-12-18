import Proofs.QConnOfX86_64Equal
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64PathResolve
import Proofs.QOpenedX86_64PathFound
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64LookupMemory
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

theorem resolvedSafe (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (spilled s) (resolved b s q) :=
  packet (linkRest (savedSafe s q) (b+241)) (inbound q) 32 (by decide)

theorem resolvedEarly (b : Word) (s : Cpu) (q : Request) :
    Stable (early s) s.mem (resolved b s q) :=
  wrote (wrote (earlySaved s q) (p:=link s) (v:=b+241) (fun _ h => .inl (.inr h)))
    (p:=frame s+88) (v:=inbound q) (fun _ h => .inl (.inl (sub 88 (by decide) h)))

theorem resolveConn (e : Boundary r b s q) (tag : q.tag = 0) (d : Live s t (b+227))
    (mem : t.mem = saved s q) (x : arg t = ptr s) (y : ptr t = arg s) :
    ∃ u w v, Part r b s q resolvePath t u ∧ Piece r b s q u w .resolve ∧
      Part r b s q foundPath w v ∧
      Live s v (if inbound q = 0 then (b+326) else (b+251)) ∧
      v.mem = resolved b s q ∧ v.regs.r8 = inbound q := by
  obtain ⟨u,part,pc,running,sp,held,memory,p0,p1,p2⟩ := stepResolve e d mem (savedSafe s q) x y
  have back : ret u = (b+241) := by
    unfold ret
    rw [sp,memory]
    exact stored _ _ _
  have args : resolveArgs b s u q := ⟨⟨pc,running,sp,back,p0,p1,memory,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  have en := e.resolveEntry tag u args
  obtain ⟨w,run,_,site,top,status,mem,env,_,kept⟩ := QConnOf.X86_64.executes _ _ _ en
  have live : Live s w (b+241) := by
    refine ⟨site.trans back,status,top.trans ?_,keepChain held ?_⟩
    · rw [sp]; unfold link; bv_omega
    simp only [VarintLength.X86_64.ambient, Prod.mk.injEq] at env
    exact ⟨kept .rbx (by simp),kept .rbp (by simp),kept .r12 (by simp),kept .r13 (by simp),kept .r14 (by simp),kept .r15 (by simp),env⟩
  have result : w.mem = resolved b s q := by
    rw [mem, QConnOf.X86_64.referenceMemory, memory, show QConnOf.X86_64.resultAddr u = frame s+88 from p2]
    rfl
  have value : read (resolved b s q) (frame s+88) = inbound q :=
    stored (write (saved s q) (link s) (b+241)) _ _
  obtain ⟨v,part2,d,m,h⟩ := stepFound e live result (resolvedSafe b s q) value
  exact ⟨u,w,v,part,⟨args,en,run⟩,part2,d,m,h⟩

end Libp2p.QOpened.X86_64
