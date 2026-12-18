import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64BeforeAlloc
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


theorem readDisjoint {a : Word} (i j : Nat) (hi : i+8 ≤ j ∨ j+8 ≤ i) (hj : i+8 ≤ 2^64) (hk : j+8 ≤ 2^64) (v : Word) :
    read (write m (a+word j) v) (a+word i) = read m (a+word i) := by
  have change : Stable (Region (a+word j) 8) m (write m (a+word j) v) :=
    (self _ _).word (fun _ w => w)
  apply change.read
  rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
  unfold word at eq; bv_omega


theorem readLink (_e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ 152) (v : Word) :
    read (write m (link s) v) (frame s+word i) = read m (frame s+word i) := by
  have change : Stable (Region (link s) 8) m (write m (link s) v) :=
    wrote (self _ _) (fun _ h => h)
  apply change.read
  rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
  unfold link word at eq; bv_omega

theorem stateLink (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ q.extent) (v : Word) :
    read (write m (link s) v) (ptr s+word i) = read m (ptr s+word i) := by
  have change : Stable (Region (link s) 8) m (write m (link s) v) :=
    wrote (self _ _) (fun _ h => h)
  exact change.read (fun _ h g => e.stackApart _ (.inr g) (sub i hi h))


theorem preparedSafe (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (spilled s) (write (allocMem b s q) (link s) (b+177)) := by
  have reason := packet (connectedSafe b s q) 4 0 (by decide)
  have count := packet reason (word q.count) 24 (by decide)
  have size := packet count (word (bytes q)) 40 (by decide)
  exact linkRest size (b+177)

def heapWrites (s : Cpu) (q : Request) (x : Word) :=
  Region (frame s+72) 8 x ∨ Region (ptr s) q.extent x

theorem heapEffect (a : Mem) (s : Cpu) (v : HeapAlloc.Valid q.heap) :
    Stable (heapWrites s q) a (HeapAlloc.expected write (ptr s) (frame s+72) q.heap a) := by
  have rest (xs : List HeapAlloc.Edit) (h : StateOnly q.heap xs) (m : Mem)
      (st : Stable (heapWrites s q) a m) :
      Stable (heapWrites s q) a (HeapAlloc.applyEdits write (ptr s) (frame s+72) m xs) := by
    induction xs generalizing m with
    | nil => exact st
    | cons x xs ih =>
      obtain ⟨j,eq,slot⟩ := h x (.head _)
      change Stable _ _ (HeapAlloc.applyEdits write (ptr s) (frame s+72)
        (write m (x.1.elim (frame s+72) (fun j => ptr s+word j)) x.2) xs)
      rw [eq]
      apply ih (fun _ he => h _ (.tail _ he))
      exact wrote st (p:=ptr s+word j) (v:=x.2) (fun _ g => .inr (sub j slot.2 g))
  obtain ⟨tail,eq,h⟩ := allocationPlan v
  unfold HeapAlloc.expected
  rw [eq]
  exact rest tail h (write a (frame s+72) (allocation q))
    (wrote (self _ _) (p:=frame s+72) (v:=allocation q) (fun _ g => .inl g))

theorem heapStable (b : Word) (s : Cpu) (v : HeapAlloc.Valid q.heap) :
    Stable (heapWrites s q) (write (allocMem b s q) (link s) (b+177)) (allocate b s q) :=
  heapEffect (write (allocMem b s q) (link s) (b+177)) s v

theorem allocatedSafe (e : Boundary r b s q) (ok : online q) :
    Stable (Rest s q) (spilled s) (allocate b s q) := by
  apply chain (preparedSafe b s q)
  apply weaken (heapStable b s (e.valid.heap ok))
  rintro x (h|h)
  · left
    apply sub (n:=8) 16 (by decide)
    simpa [word,BitVec.add_assoc] using h
  · exact .inr (.inr (.inl h))

theorem allocatedRead (e : Boundary r b s q) (ok : online q) :
    read (allocate b s q) (frame s+72) = allocation q := by
  apply allocationRead (e.valid.heap ok) (write (allocMem b s q) (link s) (b+177)) (ptr s) (frame s+72) write read
  · exact fun m x => stored m _ x
  intro m j hj v
  have st : Stable (Region (ptr s) q.extent) m (write m (ptr s+word j) v) :=
    wrote (self _ _) (p:=ptr s+word j) (v:=v) (fun _ g => sub j hj.2 g)
  exact st.read (fun _ g => e.stackApart _ (.inl (sub 72 (by decide) g)))

theorem heapKeeps (e : Boundary r b s q) (ok : online q)
    (i : Nat) (h : i+8 ≤ 72 ∨ 80 ≤ i) (hi : i+8 ≤ 152) :
    read (allocate b s q) (frame s+word i) = read (allocMem b s q) (frame s+word i) := by
  have st := heapStable b s (e.valid.heap ok)
  apply Eq.trans _ (readLink (m:=allocMem b s q) e i hi (b+177))
  apply st.read
  intro x hx
  have localAddr : localBytes s x := sub i hi hx
  obtain ⟨j,hj,rfl⟩ := hx
  rintro (⟨k,hk,eq⟩|g)
  · unfold word at eq; bv_omega
  · exact e.stackApart _ (.inl localAddr) g

end Libp2p.OnOpenStream.X86_64
