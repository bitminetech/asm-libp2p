import Proofs.OnOpenStreamX86_64CopyCall
import Proofs.OnOpenStreamX86_64PathSubmit
import Proofs.OnOpenStreamX86_64PathInspectOpen
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Attempt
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

theorem openCall (e : Boundary r b s q) (sel : selected q) (d : Live s t (b+258))
    (mem : t.mem = m) (cm : Copied b s q m)
    (ch : Stable (Region (ptr s) q.extent) (write (copyMem b s q) (link s) (b+258)) m) :
    ∃ u w v, Part r b s q submitPath t u ∧ Piece r b s q u w .attempt ∧
      Part r b s q inspectOpenPath w v ∧
      Live s v (if opened q = 0 then (b+350) else (b+439)) ∧
      v.mem = attempt b s m q.stream ∧ Stable (Rest s q) (spilled s) (attempt b s m q.stream) ∧
      read (attempt b s m q.stream) (frame s+56) = 4 ∧ StreamOpen.Correct q.stream := by
  have st := copySafe e sel.1 ch
  have h40 := (copyKeep e ch 56 (by decide)).trans (copySlot40 e sel.1)
  have h48 := (copyKeep e ch 64 (by decide)).trans (copySlot48 e sel.1)
  have h56 := (copyKeep e ch 72 (by decide)).trans (copySlot56 e sel.1)
  have h64 := (copyKeep e ch 80 (by decide)).trans (copySlot64 e sel.1)
  obtain ⟨u,part,pc,running,sp,held,memory,p0,p1,p2⟩ := stepSubmit e d mem st sel h48 h56 h64
  have back : ret u = (b+337) := by
    unfold ret
    rw [sp,memory]
    exact stored _ _ _
  have args : attemptArgs b s u q m := ⟨⟨pc,running,sp,back,p0,p1,memory,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  obtain ⟨w,child,d1,mw,change,why,ok⟩ := attemptReturn e args sel cm st h40 held
  obtain ⟨v,inspect,d2,mv,_⟩ := stepInspectOpen e d1 mw change (openingValue m b s q)
  exact ⟨u,w,v,part,child,inspect,d2,mv,change,why,ok⟩

end Libp2p.OnOpenStream.X86_64
