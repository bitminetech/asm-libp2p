import Proofs.StreamNewX86_64Equal
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64LookupAgreement
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64Create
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

def Later (s : Cpu) (x : Word) := Region (frame s+64) 88 x ∨ Region (link s) 8 x ∨ nested s x

theorem laterEarly (h : Stable (Later s) (saved s q) m) : Stable (early s) s.mem m := by
  apply chain (earlySaved s q)
  apply weaken h
  rintro x (u|u|u)
  · exact .inl (.inl (sub 64 (by decide) u))
  · exact .inl (.inr u)
  · exact .inr u

theorem laterWrite (h : Stable (Later s) (saved s q) m) (v : Word) (j : Nat) (hj : j+8 ≤ 88) :
    Stable (Later s) (saved s q) (write m (frame s+word (64+j)) v) := by
  apply wrote h
  intro x hx
  left
  rw [show frame s+word (64+j) = frame s+64+word j by simp [word,BitVec.ofNat_add,BitVec.add_assoc]] at hx
  exact sub j hj hx

theorem lookedLater (b : Word) (s : Cpu) (q : Request) :
    Stable (Later s) (saved s q) (looked b s q) := by
  apply chain (laterWrite (self _ _) q.tag 8 (by decide))
  apply weaken (lookupStable b s q)
  rintro x (h|h)
  · obtain ⟨j,hj,eq⟩ := h
    exact .inl ⟨j,by omega,eq⟩
  · exact .inr h

theorem resolvedLater (b : Word) (s : Cpu) (q : Request) :
    Stable (Later s) (saved s q) (resolved b s q) :=
  laterWrite (wrote (self _ _) (p:=link s) (v:=b+241) (fun _ h => .inr (.inl h))) (inbound q) 24 (by decide)

theorem laterWire (e : Boundary r b s q) (h : Stable (Later s) (saved s q) m) :
    read m (frame s+56) = q.wire := by
  apply Eq.trans _ (stored (spilled s) (frame s+56) q.wire)
  apply h.read
  rintro _ ⟨j,hj,rfl⟩ (⟨k,hk,eq⟩|⟨k,hk,eq⟩|n)
  · bv_omega
  · unfold link at eq; bv_omega
  · exact (e.privateStack _ n).1 (.inl (sub 56 (by decide) ⟨j,hj,rfl⟩))

theorem failedLater (b : Word) (s : Cpu) (ok : decision q = .create) (v : Valid q)
    (failed : allocated q = 0) :
    Stable (Later s) (saved s q) (createStream b s (resolved b s q) q.create) := by
  let u := invoke s (b+314) (ptr s) (frame s+88) (frame s+64) (createMem s (resolved b s q) q.create.wire)
  have first : Stable (Later s) (saved s q) u.mem := by
    apply wrote (p:=link s) (v:=b+314) _ (fun _ h => .inr (.inl h))
    exact laterWrite (laterWrite (resolvedLater b s q) q.create.wire 32 (by decide)) 0 40 (by decide)
  have prep := StreamNew.X86_64.pre3 u q.create
  have middle : Stable (Later s) (saved s q) (StreamNew.X86_64.prepared u q.create) := by
    apply chain first
    apply weaken prep
    rintro x ⟨j,hj,eq⟩
    refine .inr (.inr ⟨1208+j,by omega,?_⟩)
    change x = link s-72+word j at eq
    unfold word at eq; bv_omega
  have full : Stable (Later s) (saved s q)
      (write (StreamNew.X86_64.prepared u q.create) (StreamNew.X86_64.link u) (b-49520+88)) := by
    apply wrote middle
    rintro x ⟨j,hj,eq⟩
    refine .inr (.inr ⟨1200+j,by omega,?_⟩)
    change x = link s-72-8+word j at eq
    unfold word at eq; bv_omega
  unfold createStream StreamNew.X86_64.result
  rw [StreamNew.reference,if_pos (show StreamNew.slot q.create = 0 from failed)]
  apply StreamNew.reserveKeeps write (Stable (Later s) (saved s q)) _ full _ _ _ (v.create ok)
  · exact fun nz => False.elim (nz failed)
  · exact fun nz => False.elim (nz failed)
  · intro n hn
    exact laterWrite hn (StreamNew.slot q.create) 0 (by decide)

end Libp2p.QOpened.X86_64
