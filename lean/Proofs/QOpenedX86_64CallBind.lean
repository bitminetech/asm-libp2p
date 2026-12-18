import Proofs.QStreamBindX86_64Equal
import Proofs.HeapAllocX86_64Memory
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64PathBind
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

theorem callBind (e : Boundary r b s q) (ok : binds q) (d : Live s t (b+363))
    (m : t.mem = pending b s q) (st : Stable (Rest s q) (spilled s) (pending b s q)) :
    ∃ u w, Part r b s q bindPath t u ∧ Piece r b s q u w .bind ∧ Live s w (b+378) ∧
      w.mem = bindStream b s (pending b s q) q.binding ∧ Stable (Rest s q) (spilled s) w.mem := by
  obtain ⟨u,part,pc,running,sp,held,memory,p0,p1⟩ := stepBind e d m st
  have back : ret u = (b+378) := by
    unfold ret
    rw [sp,memory]
    exact stored _ _ _
  have args : bindArgs b s u q := ⟨pc,running,sp,back,p0,p1,memory,held.2.2.2.2.2.2.2.2.2.1⟩
  have en := e.bindEntry ok u args
  obtain ⟨w,run,_,site,top,status,mem,env,_,kept⟩ := QStreamBind.X86_64.executes _ _ _ en
  have live : Live s w (b+378) := by
    refine ⟨site.trans back,status,top.trans ?_,keepChain held ?_⟩
    · rw [sp]; unfold link; bv_omega
    simp only [VarintLength.X86_64.ambient, Prod.mk.injEq] at env
    exact ⟨kept .rbx (by simp),kept .rbp (by simp),kept .r12 (by simp),kept .r13 (by simp),kept .r14 (by simp),kept .r15 (by simp),env⟩
  refine ⟨u,w,part,⟨args,en,run⟩,live,?_,?_⟩
  · rw [mem]
    let v := invoke s (b+378) (ptr s) (frame s+56) (0) (pending b s q)
    have memory' : u.mem = v.mem := memory
    have p : u.regs.rdi = v.regs.rdi := p0
    change QStreamBind.X86_64.referenceMemory u q.binding = QStreamBind.X86_64.referenceMemory v q.binding
    simp only [QStreamBind.X86_64.referenceMemory,QStreamBind.X86_64.handleAddr,QStreamBind.X86_64.stateAddr,memory',p]
  · have space := e.bindSpace ok u args
    have delta : Stable (Rest s q) u.mem (QStreamBind.X86_64.referenceMemory u q.binding) := by
      obtain ⟨_,_,eq,_,away⟩ := QStreamBind.X86_64.equal.memorySafety _ _ _ en
      rw [eq] at away
      intro x hx
      exact away x (fun h => hx (.inr (.inr (space x h))))
    rw [mem]
    rw [memory] at delta
    exact chain (linkRest (st) (b+378)) delta

end Libp2p.QOpened.X86_64
